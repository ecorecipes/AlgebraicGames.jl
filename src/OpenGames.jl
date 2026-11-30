#=
Open Games: parameterized lenses with strategy spaces and equilibrium predicates.

An OpenGame G: (X, S) → (Y, R) is:
- play:     strategies → Lens   (given a strategy profile, produce a bidirectional computation)
- evaluate: (strategies, context) → diagnostics  (check equilibrium)

Composition operators mirror the lens composition:
- Sequential (⋅, or ∘ in Base's right-to-left order): leader-follower / Stackelberg structure
- Parallel (⊗): simultaneous moves / multi-group structure
=#

"""
    Context

The "rest of the game" as seen from a sub-game. Provides:
- `state`: the forward input (what the sub-game observes)
- `continuation`: maps forward output to backward input (payoff signal)

For a complete game, use [`trivial_context`](@ref).
"""
struct Context{S,F}
    state::S
    continuation::F
end

"""Trivial context for a complete (closed) game."""
trivial_context() = Context(nothing, _ -> nothing)

"""
    OpenGame

A compositional game with strategy-parameterized bidirectional computation
and equilibrium checking.

# Fields
- `players::Vector{String}`: names of decision-making agents in this game
- `play`: `AbstractDict -> Lens` — given strategies, produce the game's lens
- `evaluate`: `(AbstractDict, Context) -> Vector{DiagnosticInfo}` — check equilibrium
"""
struct OpenGame{P,E}
    players::Vector{String}
    play::P
    evaluate::E
end

function _validate_actions(name::AbstractString, actions)
    acts = collect(actions)
    isempty(acts) &&
        throw(EquilibriumCheckError("Action space for player `$name` must be non-empty"))
    return acts
end

# --- Atomic Games (Primitives) ---

"""
    decision(name, action_space; atol=1e-10) -> OpenGame

A decision node: player `name` observes forward input `x`, chooses an action
from `action_space`, and receives a payoff via the backward channel.

`action_space` can be a collection or a function `x -> collection`.
Verifies both action feasibility (`y ∈ action_space`) and best-response optimality
within tolerance `atol`.
"""
function decision(name::String, action_space; atol::Float64=1e-10)
    actions_fn = action_space isa Function ? action_space : (_ -> action_space)
    return OpenGame([name],
                    strategies -> Lens(x -> begin
                                           y = strategies[name](x)
                                           (y, identity)
                                       end),
                    (strategies, ctx) -> begin
                        haskey(strategies, name) ||
                            throw(EquilibriumCheckError("Missing strategy for player `$name`"))
                        x = ctx.state
                        acts = _validate_actions(name, actions_fn(x))
                        y = strategies[name](x)
                        feasible = y in acts
                        current_payoff = Float64(ctx.continuation(y))
                        best_payoff = -Inf
                        best_action = acts[1]
                        for a in acts
                            p = Float64(ctx.continuation(a))
                            if p > best_payoff
                                best_payoff = p
                                best_action = a
                            end
                        end
                        is_eq = feasible && (current_payoff >= best_payoff - atol)
                        return [DiagnosticInfo(name, is_eq, current_payoff, best_payoff,
                                               best_action, y)]
                    end)
end

"""
    continuous_decision(name; best_response, atol=1e-10) -> OpenGame

A decision node with continuous action space. Instead of enumerating actions,
uses an analytical `best_response(x, continuation)` function to find the optimum.
"""
function continuous_decision(name::String; best_response::Function, atol::Float64=1e-10)
    return OpenGame([name],
                    strategies -> Lens(x -> begin
                                           y = strategies[name](x)
                                           (y, identity)
                                       end),
                    (strategies, ctx) -> begin
                        haskey(strategies, name) ||
                            throw(EquilibriumCheckError("Missing strategy for player `$name`"))
                        x = ctx.state
                        current_action = strategies[name](x)
                        current_payoff = Float64(ctx.continuation(current_action))
                        optimal_action = best_response(x, ctx.continuation)
                        optimal_payoff = Float64(ctx.continuation(optimal_action))
                        return [DiagnosticInfo(name,
                                               current_payoff >= optimal_payoff - atol,
                                               current_payoff, optimal_payoff,
                                               optimal_action, current_action)]
                    end)
end

"""
    structural(f, g) -> OpenGame

A structural (non-strategic) node: applies `f` forward and `g` backward.
No players, no equilibrium constraints.
"""
function structural(f, g)
    return OpenGame(String[], _ -> pure_lens(f, g), (_, _) -> DiagnosticInfo[])
end

"""
    counit(f=identity) -> OpenGame

Closes a game by computing payoffs from forward output.
Forward: `x → nothing`. Backward: `nothing → f(x)`.
"""
function counit(f=identity)
    return OpenGame(String[], _ -> payoff_lens(f), (_, _) -> DiagnosticInfo[])
end

"""Identity open game: no players, identity play lens, and no equilibrium constraints."""
identity_game() = structural(identity, identity)

# --- Composition ---

"""
    compose_sequential(g1, g2) -> OpenGame

Sequential composition: `g1` feeds into `g2`.

    Forward:  x →[g1]→ y →[g2]→ z
    Backward: s ←[g1]← r ←[g2]← q

Models leader-follower / Stackelberg structure.
"""
function compose_sequential(g1::OpenGame, g2::OpenGame)
    return OpenGame(vcat(g1.players, g2.players),
                    strategies -> compose_seq(g1.play(strategies), g2.play(strategies)),
                    (strategies, ctx) -> begin
                        lens1 = g1.play(strategies)
                        lens2 = g2.play(strategies)
                        x = ctx.state

                        ctx1 = Context(x,
                                       y -> begin
                                           z, back2 = lens2.run(y)
                                           back2(ctx.continuation(z))
                                       end)

                        y, _ = lens1.run(x)
                        ctx2 = Context(y, ctx.continuation)

                        return vcat(g1.evaluate(strategies, ctx1),
                                    g2.evaluate(strategies, ctx2))
                    end)
end

"""
    g1 ⋅ g2

Left-to-right categorical composition for open games. `g1 ⋅ g2` means
run `g1` first, then `g2`. This mirrors [`compose_sequential`](@ref).
"""
(⋅)(g1::OpenGame, g2::OpenGame) = compose_sequential(g1, g2)

"""
    g2 ∘ g1

Base Julia's right-to-left composition order for open games. `g2 ∘ g1`
means run `g1` first, then `g2`.
"""
Base.:∘(g2::OpenGame, g1::OpenGame) = compose_sequential(g1, g2)

"""
    compose_parallel(g1, g2) -> OpenGame

Parallel composition: `g1` and `g2` run simultaneously.

    Forward:  (x₁, x₂) → (y₁, y₂)
    Backward: (r₁, r₂) → (s₁, s₂)

Models simultaneous moves / multi-group structure.
State must be a tuple `(x₁, x₂)`, continuation must return a tuple `(r₁, r₂)`.
"""
function compose_parallel(g1::OpenGame, g2::OpenGame)
    return OpenGame(vcat(g1.players, g2.players),
                    strategies -> compose_par(g1.play(strategies), g2.play(strategies)),
                    (strategies, ctx) -> begin
                        lens1 = g1.play(strategies)
                        lens2 = g2.play(strategies)
                        x1, x2 = ctx.state

                        # Cache opponent equilibrium outputs once rather than per deviation
                        y1_eq, _ = lens1.run(x1)
                        y2_eq, _ = lens2.run(x2)

                        ctx1 = Context(x1, y1 -> ctx.continuation((y1, y2_eq))[1])
                        ctx2 = Context(x2, y2 -> ctx.continuation((y1_eq, y2))[2])

                        return vcat(g1.evaluate(strategies, ctx1),
                                    g2.evaluate(strategies, ctx2))
                    end)
end

"""
    g1 ⊗ g2

Tensor product / parallel composition for open games. Equivalent to
[`compose_parallel`](@ref).
"""
(⊗)(g1::OpenGame, g2::OpenGame) = compose_parallel(g1, g2)

"""
    𝟙(OpenGame)

Identity morphism for the executable open-game layer.
"""
𝟙(::Type{OpenGame}) = identity_game()

"""
    braid_game() -> OpenGame
    braid(OpenGame) -> OpenGame

Structural symmetry morphism for the binary tensor product of open games.
"""
braid_game() = structural(x -> (x[2], x[1]), r -> (r[2], r[1]))

braid(::Type{OpenGame}) = braid_game()

# --- Convenience Constructors ---

"""
    simultaneous_game(players, action_spaces, payoffs; atol=1e-10) -> OpenGame

Build a simultaneous-move game where all players choose independently.

- `players`: vector of player names
- `action_spaces`: vector of action sets (or functions `obs -> actions`)
- `payoffs`: `(a₁, a₂, ...) -> (p₁, p₂, ...)` maps joint actions to payoffs
"""
function simultaneous_game(players::Vector{String}, action_spaces, payoffs::Function;
                           atol::Float64=1e-10)
    n = length(players)
    length(action_spaces) == n ||
        throw(EquilibriumCheckError("Expected $n action spaces for $n players, got $(length(action_spaces))"))
    if n == 0
        return OpenGame(String[],
                        _ -> payoff_lens(_ -> payoffs()),
                        (_, _) -> DiagnosticInfo[])
    end

    function observations(state)
        if n == 1
            return (state,)
        elseif state isa Tuple && length(state) == n
            return state
        end
        throw(EquilibriumCheckError("Simultaneous game with $n players expects a state tuple of length $n"))
    end

    players_copy = collect(players)
    return OpenGame(players_copy,
                    strategies -> Lens(state -> begin
                                           obs = observations(state)
                                           actions = ntuple(i -> strategies[players_copy[i]](obs[i]),
                                                            n)
                                           (nothing, _ -> payoffs(actions...))
                                       end),
                    (strategies, ctx) -> begin
                        obs = observations(ctx.state)
                        for p in players_copy
                            haskey(strategies, p) ||
                                throw(EquilibriumCheckError("Missing strategy for player `$p`"))
                        end
                        current_actions = ntuple(i -> strategies[players_copy[i]](obs[i]),
                                                 n)
                        current_payoffs = payoffs(current_actions...)

                        diagnostics = DiagnosticInfo[]
                        for i in 1:n
                            raw_as = action_spaces[i] isa Function ?
                                     action_spaces[i](obs[i]) : action_spaces[i]
                            as = _validate_actions(players_copy[i], raw_as)
                            current_action = current_actions[i]
                            feasible = current_action in as
                            current_payoff = Float64(current_payoffs[i])
                            best_payoff = -Inf
                            best_action = as[1]
                            for alt in as
                                alt_actions = collect(Any, current_actions)
                                alt_actions[i] = alt
                                alt_payoffs = payoffs(alt_actions...)
                                p_alt = Float64(alt_payoffs[i])
                                if p_alt > best_payoff
                                    best_payoff = p_alt
                                    best_action = alt
                                end
                            end
                            is_eq = feasible && (current_payoff >= best_payoff - atol)
                            push!(diagnostics,
                                  DiagnosticInfo(players_copy[i], is_eq,
                                                 current_payoff, best_payoff,
                                                 best_action, current_action))
                        end
                        return diagnostics
                    end)
end

"""
    sequential_game(; players, action_spaces, payoffs, subgame_perfect=false, atol=1e-10) -> OpenGame

Build a sequential game where player `i` observes all previous players' actions
`(a₁, ..., aᵢ₋₁)`.

- `players`: vector of player names (in move order)
- `action_spaces`: vector of action sets; `action_spaces[i]` can be a function
  of `(a₁, ..., aᵢ₋₁)` for information-dependent action spaces
- `payoffs`: `(a₁, ..., aₙ) -> (p₁, ..., pₙ)` maps joint actions to payoffs
- `subgame_perfect`: when `true`, verifies best-response optimality across ALL reachable
  histories (subgame-perfect equilibrium) rather than only along the equilibrium path.
"""
function sequential_game(; players, action_spaces, payoffs,
                         subgame_perfect::Bool=false, atol::Float64=1e-10)
    players_vec = String[string(p) for p in players]
    n = length(players_vec)
    length(action_spaces) == n ||
        throw(EquilibriumCheckError("Expected $n action spaces for $n players, got $(length(action_spaces))"))
    if n == 0
        return OpenGame(String[],
                        _ -> payoff_lens(_ -> payoffs()),
                        (_, _) -> DiagnosticInfo[])
    end

    function _rollout_from(strategies, prefix, start_idx, x)
        acts = Any[prefix...]
        for j in start_idx:n
            obs_j = j == 1 ? x : Tuple(acts[1:(j - 1)])
            push!(acts, strategies[players_vec[j]](obs_j))
        end
        return acts
    end

    function _eval_payoffs(acts, ctx)
        ext = ctx.continuation(Tuple(acts))
        return ext === nothing ? payoffs(acts...) : ext
    end

    return OpenGame(players_vec,
                    strategies -> Lens(x -> begin
                                           acts = _rollout_from(strategies, Any[], 1, x)
                                           (Tuple(acts),
                                            r -> r === nothing ? payoffs(acts...) : r)
                                       end),
                    (strategies, ctx) -> begin
                        x = ctx.state
                        for p in players_vec
                            haskey(strategies, p) ||
                                throw(EquilibriumCheckError("Missing strategy for player `$p`"))
                        end
                        actions = _rollout_from(strategies, Any[], 1, x)
                        all_payoffs = _eval_payoffs(actions, ctx)

                        diagnostics = DiagnosticInfo[]
                        for i in 1:n
                            obs_i = i == 1 ? x : Tuple(actions[1:(i - 1)])
                            raw_as = action_spaces[i] isa Function ?
                                     action_spaces[i](obs_i) : action_spaces[i]
                            as = _validate_actions(players_vec[i], raw_as)
                            current_action = actions[i]
                            feasible = current_action in as
                            current_payoff = Float64(all_payoffs[i])

                            best_payoff = -Inf
                            best_action = as[1]
                            for alt in as
                                alt_actions = _rollout_from(strategies,
                                                            Any[actions[1:(i - 1)]..., alt],
                                                            i + 1, x)
                                alt_payoffs = _eval_payoffs(alt_actions, ctx)
                                p_alt = Float64(alt_payoffs[i])
                                if p_alt > best_payoff
                                    best_payoff = p_alt
                                    best_action = alt
                                end
                            end
                            is_eq = feasible && (current_payoff >= best_payoff - atol)

                            # Optional full off-path subgame perfection check
                            if subgame_perfect && is_eq && i > 1
                                # Enumerate all finite histories up to player i-1
                                histories = [Any[]]
                                for k in 1:(i - 1)
                                    next_h = Vector{Any}[]
                                    for h in histories
                                        obs_k = k == 1 ? x : Tuple(h)
                                        ak = action_spaces[k] isa Function ?
                                             action_spaces[k](obs_k) : action_spaces[k]
                                        for a in ak
                                            push!(next_h, Any[h..., a])
                                        end
                                    end
                                    histories = next_h
                                end
                                for h in histories
                                    obs_h = Tuple(h)
                                    raw_h = action_spaces[i] isa Function ?
                                            action_spaces[i](obs_h) : action_spaces[i]
                                    as_h = _validate_actions(players_vec[i], raw_h)
                                    act_h = strategies[players_vec[i]](obs_h)
                                    if !(act_h in as_h)
                                        is_eq = false
                                        break
                                    end
                                    acts_h = _rollout_from(strategies, Any[h..., act_h],
                                                           i + 1, x)
                                    p_cur = Float64(_eval_payoffs(acts_h, ctx)[i])
                                    for alt in as_h
                                        alt_h = _rollout_from(strategies, Any[h..., alt],
                                                              i + 1, x)
                                        if Float64(_eval_payoffs(alt_h, ctx)[i]) >
                                           p_cur + atol
                                            is_eq = false
                                            break
                                        end
                                    end
                                    is_eq || break
                                end
                            end

                            push!(diagnostics,
                                  DiagnosticInfo(players_vec[i], is_eq,
                                                 current_payoff, best_payoff,
                                                 best_action, current_action))
                        end
                        return diagnostics
                    end)
end
