#=
Equilibrium checking and diagnostics for open games.
=#

"""
    DiagnosticInfo

Per-player equilibrium diagnostic, recording whether the current strategy
is a feasible best response and what the optimal deviation would be.
"""
struct DiagnosticInfo{A}
    player::String
    is_equilibrium::Bool
    current_payoff::Float64
    optimal_payoff::Float64
    optimal_action::A
    current_action::A
end

function DiagnosticInfo(
        player::String, is_equilibrium::Bool,
        current_payoff::Float64, optimal_payoff::Float64,
        optimal_action, current_action
    )
    T = promote_type(typeof(optimal_action), typeof(current_action))
    return DiagnosticInfo{T}(
        player, is_equilibrium, current_payoff, optimal_payoff,
        convert(T, optimal_action), convert(T, current_action)
    )
end

"""
    check_equilibrium(game, strategies; state=nothing, continuation=(_ -> nothing)) -> Vector{DiagnosticInfo}

Check whether `strategies` form an equilibrium of `game`.

- `game`: an [`OpenGame`](@ref)
- `strategies`: `AbstractDict` mapping player names (`String`) to strategy functions
- `state`: initial forward input (default: `nothing` for complete games)
- `continuation`: backward payoff continuation function
"""
function check_equilibrium(
        game::OpenGame, strategies::AbstractDict;
        state = nothing, continuation = (_ -> nothing)
    )
    ctx = Context(state, continuation)
    return game.evaluate(strategies, ctx)
end

"""
    is_game_equilibrium(game::OpenGame, strategies::AbstractDict; kwargs...) -> Bool

Check if `strategies` form a Nash / subgame equilibrium of `game` (all players playing
feasible best responses). This is the clash-free exported name; when `SocioEcologicalGames`
is also loaded, `SocioEcologicalGames.is_nash_equilibrium(game::OpenGame, ...)` dispatches
here automatically.
"""
function is_game_equilibrium(game::OpenGame, strategies::AbstractDict; kwargs...)
    diags = check_equilibrium(game, strategies; kwargs...)
    return all(d.is_equilibrium for d in diags)
end

# Unexported compatibility alias (avoids export clash with SocioEcologicalGames.is_nash_equilibrium)
const is_nash_equilibrium = is_game_equilibrium

"""
    print_diagnostics(diagnostics; io=stdout)

Print a formatted summary of equilibrium diagnostics.
"""
function print_diagnostics(diagnostics::AbstractVector{<:DiagnosticInfo}; io::IO = stdout)
    all_eq = all(d.is_equilibrium for d in diagnostics)
    println(io, "Equilibrium: ", all_eq ? "YES" : "NO")
    println(io, "-"^60)
    for d in diagnostics
        status = d.is_equilibrium ? "OK" : "NO"
        @printf(
            io, "  [%s] %-15s  action=%-10s  payoff=%8.4f",
            status, d.player, d.current_action, d.current_payoff
        )
        if !d.is_equilibrium
            @printf(
                io, "  -> deviate to %-10s (payoff=%8.4f)",
                d.optimal_action, d.optimal_payoff
            )
        end
        println(io)
    end
    return
end

# ------------------------------------------------------------------------------
# Pure-Strategy Nash Equilibrium Enumeration & Lossless Bimatrix Adapters
# ------------------------------------------------------------------------------

struct _DefaultStateSentinel end
const _DEFAULT_STATE = _DefaultStateSentinel()

_const_strategy(val) = _ -> val

"""
    PureEquilibrium

Immutable solution record returned by [`enumerate_pure_equilibria`](@ref) (and its
compatibility alias `AlgebraicGames.pure_nash_equilibria`). Fields:

- `profile`: `Vector{Any}` of equilibrium pure actions in `players` order.
- `players`: `Vector{String}` of player names.
- `payoffs`: `Vector{Float64}` of equilibrium payoffs per player.
- `welfare`: utilitarian social welfare `sum(payoffs)`.
- `diagnostics`: `Vector{DiagnosticInfo}` returned by [`check_equilibrium`](@ref).
"""
struct PureEquilibrium
    profile::Vector{Any}
    players::Vector{String}
    payoffs::Vector{Float64}
    welfare::Float64
    diagnostics::Vector{DiagnosticInfo}
end

function _resolve_action_spaces(players::Vector{String}, action_spaces)
    n = length(players)
    if action_spaces isa AbstractDict
        out = Vector{Vector{Any}}(undef, n)
        for (i, p) in enumerate(players)
            raw = if haskey(action_spaces, p)
                action_spaces[p]
            elseif haskey(action_spaces, Symbol(p))
                action_spaces[Symbol(p)]
            else
                throw(EquilibriumCheckError("Missing action space for player `$p`"))
            end
            acts = collect(Any, raw)
            isempty(acts) &&
                throw(EquilibriumCheckError("Action space for player `$p` must be non-empty"))
            out[i] = acts
        end
        return out
    end
    length(action_spaces) == n ||
        throw(EquilibriumCheckError("Expected $n action spaces for $n players, got $(length(action_spaces))"))
    out = Vector{Vector{Any}}(undef, n)
    for i in 1:n
        acts = collect(Any, action_spaces[i])
        isempty(acts) &&
            throw(EquilibriumCheckError("Action space for player `$(players[i])` must be non-empty"))
        out[i] = acts
    end
    return out
end

function _default_matrix_labels(labels, prefix::AbstractString, n::Int)
    if labels === nothing
        return Symbol[Symbol(prefix, i) for i in 1:n]
    end
    vec_l = collect(labels)
    length(vec_l) == n ||
        throw(EquilibriumCheckError("Expected $n action labels, got $(length(vec_l))"))
    allunique(vec_l) ||
        throw(EquilibriumCheckError("Action labels must be unique, got $vec_l"))
    return vec_l
end

"""
    bimatrix_open_game(A, B; row_actions = nothing, col_actions = nothing,
                       players = ("player1", "player2"), atol = 1e-10) -> OpenGame
    bimatrix_open_game(A; actions = nothing, players = ("player1", "player2"),
                       atol = 1e-10) -> OpenGame

Construct a two-player simultaneous [`OpenGame`](@ref) losslessly from payoff matrices
`A` (row player) and `B` (column player) of identical dimensions `m × n`. The single-matrix
overload constructs a symmetric game with `B = transpose(A)`.

Use [`to_bimatrix_payoffs`](@ref) to recover `(A, B)` losslessly from any two-player
`OpenGame`, or [`to_bimatrix_game`](@ref) when `SocioEcologicalGames` is loaded.
"""
function bimatrix_open_game(
        A::AbstractMatrix{<:Real}, B::AbstractMatrix{<:Real};
        row_actions = nothing, col_actions = nothing,
        players::Tuple{Union{AbstractString, Symbol}, Union{AbstractString, Symbol}} = ("player1", "player2"),
        atol::Real = 1.0e-10
    )
    size(A) == size(B) ||
        throw(EquilibriumCheckError("Payoff matrices A $(size(A)) and B $(size(B)) must have identical dimensions"))
    m, n = size(A)
    (m >= 1 && n >= 1) ||
        throw(EquilibriumCheckError("Payoff matrices must be non-empty, got $(size(A))"))
    Af = Matrix{Float64}(A)
    Bf = Matrix{Float64}(B)
    all(isfinite, Af) || throw(EquilibriumCheckError("Payoff matrix A must contain finite values"))
    all(isfinite, Bf) || throw(EquilibriumCheckError("Payoff matrix B must contain finite values"))
    ra = _default_matrix_labels(row_actions, "r", m)
    ca = _default_matrix_labels(col_actions, "c", n)
    p1 = string(players[1])
    p2 = string(players[2])
    p1 != p2 || throw(EquilibriumCheckError("Player names must be distinct, got `$p1`"))
    r_idx = Dict{Any, Int}(a => i for (i, a) in enumerate(ra))
    c_idx = Dict{Any, Int}(a => j for (j, a) in enumerate(ca))
    return simultaneous_game(
        [p1, p2], [ra, ca],
        (a1, a2) -> (Af[r_idx[a1], c_idx[a2]], Bf[r_idx[a1], c_idx[a2]]);
        atol = Float64(atol)
    )
end

function bimatrix_open_game(
        A::AbstractMatrix{<:Real}; actions = nothing,
        players::Tuple{Union{AbstractString, Symbol}, Union{AbstractString, Symbol}} = ("player1", "player2"),
        atol::Real = 1.0e-10
    )
    m, n = size(A)
    m == n || throw(EquilibriumCheckError("Symmetric payoff matrix A must be square, got $(size(A))"))
    acts = _default_matrix_labels(actions, "a", m)
    return bimatrix_open_game(
        A, permutedims(A); row_actions = acts, col_actions = copy(acts), players, atol
    )
end

"""
    to_bimatrix_payoffs(game::OpenGame, row_actions, col_actions;
                        state = (nothing, nothing),
                        continuation = (_ -> nothing)) -> NamedTuple

Losslessly extract the `m × n` payoff matrices `(A, B)` of a two-player [`OpenGame`](@ref)
by evaluating every pure action pair `(r, c) ∈ row_actions × col_actions` through
[`check_equilibrium`](@ref). Returns a `NamedTuple` with fields
`(A, B, row_actions, col_actions, players)`.
"""
function to_bimatrix_payoffs(
        game::OpenGame, row_actions, col_actions;
        state = (nothing, nothing), continuation = (_ -> nothing)
    )
    length(game.players) == 2 ||
        throw(EquilibriumCheckError("to_bimatrix_payoffs requires a 2-player OpenGame, got $(length(game.players)) players"))
    ra = collect(row_actions)
    ca = collect(col_actions)
    isempty(ra) && throw(EquilibriumCheckError("row_actions must be non-empty"))
    isempty(ca) && throw(EquilibriumCheckError("col_actions must be non-empty"))
    p1, p2 = game.players[1], game.players[2]
    m, n = length(ra), length(ca)
    A = Matrix{Float64}(undef, m, n)
    B = Matrix{Float64}(undef, m, n)
    for (i, r) in enumerate(ra), (j, c) in enumerate(ca)
        strats = Dict{String, Any}(p1 => _const_strategy(r), p2 => _const_strategy(c))
        diags = check_equilibrium(game, strats; state, continuation)
        p1_found = false
        p2_found = false
        for d in diags
            if d.player == p1 && !p1_found
                A[i, j] = d.current_payoff
                p1_found = true
            elseif d.player == p2 && !p2_found
                B[i, j] = d.current_payoff
                p2_found = true
            end
        end
        (p1_found && p2_found) ||
            throw(EquilibriumCheckError("Failed to extract payoffs for players ($p1, $p2) at profile ($r, $c)"))
    end
    return (A = A, B = B, row_actions = ra, col_actions = ca, players = (p1, p2))
end

"""
    enumerate_pure_equilibria(game::OpenGame, action_spaces; state = ...,
                              continuation = (_ -> nothing)) -> Vector{PureEquilibrium}
    enumerate_pure_equilibria(A, B; row_actions = nothing, col_actions = nothing,
                              players = ("player1", "player2"),
                              atol = 1e-10) -> Vector{PureEquilibrium}
    enumerate_pure_equilibria(payoffs::AbstractVector{<:AbstractArray{<:Real}};
                              action_spaces = nothing, players = nothing,
                              atol = 1e-10) -> Vector{PureEquilibrium}

Enumerate every pure-strategy Nash equilibrium of an arbitrary `N`-player [`OpenGame`](@ref),
a two-player bimatrix pair `(A, B)`, or an `N`-player payoff-tensor vector `payoffs`.

- For `OpenGame`, `action_spaces` may be a length-`N` vector/tuple of finite action
  collections (in `game.players` order) or an `AbstractDict` keyed by player name.
  By default, `state` is `nothing` for 1-player games and `ntuple(_ -> nothing, N)` for
  `N ≥ 2` players (matching [`simultaneous_game`](@ref) and `decision ⊗ decision`).
- This is the clash-free exported name matching [`is_game_equilibrium`](@ref);
  `AlgebraicGames.pure_nash_equilibria` is an unexported compatibility alias, and when
  `SocioEcologicalGames` is also loaded, `SocioEcologicalGames.pure_nash_equilibria(game::OpenGame, ...)`
  dispatches here automatically.
"""
function enumerate_pure_equilibria(
        game::OpenGame, action_spaces;
        state = _DEFAULT_STATE, continuation = (_ -> nothing)
    )
    players = game.players
    N = length(players)
    N >= 1 || throw(EquilibriumCheckError("Cannot enumerate pure equilibria of a 0-player game"))
    acts = _resolve_action_spaces(players, action_spaces)
    eff_state = state === _DEFAULT_STATE ? (N == 1 ? nothing : ntuple(_ -> nothing, N)) : state
    dims = Tuple(Int[length(a) for a in acts])
    eqs = PureEquilibrium[]
    for idx in CartesianIndices(dims)
        prof = Vector{Any}(undef, N)
        strats = Dict{String, Any}()
        for p in 1:N
            a_p = acts[p][idx[p]]
            prof[p] = a_p
            strats[players[p]] = _const_strategy(a_p)
        end
        diags = check_equilibrium(game, strats; state = eff_state, continuation)
        if all(d -> d.is_equilibrium, diags)
            p_map = Dict{String, Float64}(d.player => d.current_payoff for d in diags)
            payoffs = Float64[p_map[p] for p in players]
            push!(eqs, PureEquilibrium(prof, copy(players), payoffs, sum(payoffs), diags))
        end
    end
    return eqs
end

function enumerate_pure_equilibria(
        A::AbstractMatrix{<:Real}, B::AbstractMatrix{<:Real};
        row_actions = nothing, col_actions = nothing,
        players::Tuple{Union{AbstractString, Symbol}, Union{AbstractString, Symbol}} = ("player1", "player2"),
        atol::Real = 1.0e-10
    )
    m, n = size(A)
    ra = _default_matrix_labels(row_actions, "r", m)
    ca = _default_matrix_labels(col_actions, "c", n)
    og = bimatrix_open_game(A, B; row_actions = ra, col_actions = ca, players, atol)
    return enumerate_pure_equilibria(og, [ra, ca]; state = (nothing, nothing))
end

function enumerate_pure_equilibria(
        payoffs::AbstractVector{<:AbstractArray{<:Real}};
        action_spaces = nothing, players = nothing, atol::Real = 1.0e-10
    )
    N = length(payoffs)
    N >= 1 || throw(EquilibriumCheckError("payoffs must contain at least one player"))
    dims = size(payoffs[1])
    length(dims) == N ||
        throw(EquilibriumCheckError("Each payoff array must have $N dimensions, got $(length(dims))"))
    all(>=(1), dims) ||
        throw(EquilibriumCheckError("Every player must have at least one action, got $dims"))
    pf = Vector{Array{Float64}}(undef, N)
    for p in 1:N
        size(payoffs[p]) == dims ||
            throw(EquilibriumCheckError("Payoff array $p has size $(size(payoffs[p])), expected $dims"))
        arr = Array{Float64}(payoffs[p])
        all(isfinite, arr) ||
            throw(EquilibriumCheckError("Payoff array $p contains non-finite values"))
        pf[p] = arr
    end
    pnames = if players === nothing
        String["player$p" for p in 1:N]
    else
        length(players) == N ||
            throw(EquilibriumCheckError("Expected $N player names, got $(length(players))"))
        ps = String[string(p) for p in players]
        allunique(ps) || throw(EquilibriumCheckError("Player names must be distinct, got $ps"))
        ps
    end
    acts = Vector{Vector{Any}}(undef, N)
    for p in 1:N
        if action_spaces === nothing
            acts[p] = Any[Symbol("a$(p)_", i) for i in 1:dims[p]]
        else
            length(action_spaces) == N ||
                throw(EquilibriumCheckError("Expected $N action spaces, got $(length(action_spaces))"))
            acts[p] = collect(Any, _default_matrix_labels(action_spaces[p], "a$(p)_", dims[p]))
        end
    end
    act_maps = [Dict{Any, Int}(a => i for (i, a) in enumerate(acts[p])) for p in 1:N]
    og = simultaneous_game(
        pnames, acts,
        (chosen...) -> ntuple(p -> pf[p][(act_maps[q][chosen[q]] for q in 1:N)...], N);
        atol = Float64(atol)
    )
    eff_state = N == 1 ? nothing : ntuple(_ -> nothing, N)
    return enumerate_pure_equilibria(og, acts; state = eff_state)
end

# Unexported compatibility alias (avoids export clash with SocioEcologicalGames.pure_nash_equilibria)
const pure_nash_equilibria = enumerate_pure_equilibria
