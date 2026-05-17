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

For a complete game, use `trivial_context()`.
"""
struct Context
    state::Any
    continuation::Function
end

"""Trivial context for a complete (closed) game."""
trivial_context() = Context(nothing, _ -> nothing)

"""
    OpenGame

A compositional game with strategy-parameterized bidirectional computation
and equilibrium checking.

# Fields
- `players`: names of decision-making agents in this game
- `play`: `Dict{String,Any} → Lens` — given strategies, produce the game's lens
- `evaluate`: `(Dict{String,Any}, Context) → Vector{DiagnosticInfo}` — check equilibrium
"""
struct OpenGame
    players::Vector{String}
    play::Function
    evaluate::Function
end

# --- Atomic Games (Primitives) ---

"""
    decision(name, action_space) -> OpenGame

A decision node: player `name` observes forward input `x`, chooses an action
from `action_space`, and receives a payoff via the backward channel.

`action_space` can be a collection or a function `x -> collection`.
"""
function decision(name::String, action_space)
    actions_fn = action_space isa Function ? action_space : (_ -> action_space)
    OpenGame(
        [name],
        strategies -> Lens(x -> begin
            y = strategies[name](x)
            (y, identity)
        end),
        (strategies, ctx) -> begin
            x = ctx.state
            y = strategies[name](x)
            current_payoff = Float64(ctx.continuation(y))
            best_payoff = -Inf
            best_action = y
            for a in actions_fn(x)
                p = Float64(ctx.continuation(a))
                if p > best_payoff
                    best_payoff = p
                    best_action = a
                end
            end
            [DiagnosticInfo(name, current_payoff >= best_payoff - 1e-10,
                           current_payoff, best_payoff, best_action, y)]
        end
    )
end

"""
    continuous_decision(name; best_response) -> OpenGame

A decision node with continuous action space. Instead of enumerating actions,
uses an analytical `best_response(x, continuation)` function to find the optimum.
"""
function continuous_decision(name::String; best_response::Function)
    OpenGame(
        [name],
        strategies -> Lens(x -> begin
            y = strategies[name](x)
            (y, identity)
        end),
        (strategies, ctx) -> begin
            x = ctx.state
            current_action = strategies[name](x)
            current_payoff = Float64(ctx.continuation(current_action))
            optimal_action = best_response(x, ctx.continuation)
            optimal_payoff = Float64(ctx.continuation(optimal_action))
            [DiagnosticInfo(name, current_payoff >= optimal_payoff - 1e-10,
                           current_payoff, optimal_payoff, optimal_action, current_action)]
        end
    )
end

"""
    structural(f, g) -> OpenGame

A structural (non-strategic) node: applies `f` forward and `g` backward.
No players, no equilibrium constraints.
"""
function structural(f, g)
    OpenGame(String[], _ -> pure_lens(f, g), (_, _) -> DiagnosticInfo[])
end

"""
    counit(f) -> OpenGame

Closes a game by computing payoffs from forward output.
Forward: `x → nothing`. Backward: `nothing → f(x)`.
"""
function counit(f=identity)
    OpenGame(String[], _ -> payoff_lens(f), (_, _) -> DiagnosticInfo[])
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
    OpenGame(
        vcat(g1.players, g2.players),
        strategies -> compose_seq(g1.play(strategies), g2.play(strategies)),
        (strategies, ctx) -> begin
            lens1 = g1.play(strategies)
            lens2 = g2.play(strategies)
            x = ctx.state

            # Context for g1: continuation goes through g2 then external
            ctx1 = Context(x, y -> begin
                z, back2 = lens2.run(y)
                back2(ctx.continuation(z))
            end)

            # Context for g2: state is g1's output
            y, _ = lens1.run(x)
            ctx2 = Context(y, ctx.continuation)

            vcat(g1.evaluate(strategies, ctx1), g2.evaluate(strategies, ctx2))
        end
    )
end

"""
    g1 ⋅ g2

Left-to-right categorical composition for open games. `g1 ⋅ g2` means
run `g1` first, then `g2`. This mirrors `compose_sequential(g1, g2)`.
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
    OpenGame(
        vcat(g1.players, g2.players),
        strategies -> compose_par(g1.play(strategies), g2.play(strategies)),
        (strategies, ctx) -> begin
            lens1 = g1.play(strategies)
            lens2 = g2.play(strategies)
            x1, x2 = ctx.state

            # Context for g1: fix g2's play, extract g1's payoff component
            ctx1 = Context(x1, y1 -> begin
                y2, _ = lens2.run(x2)
                r = ctx.continuation((y1, y2))
                r[1]
            end)

            # Context for g2: fix g1's play, extract g2's payoff component
            ctx2 = Context(x2, y2 -> begin
                y1, _ = lens1.run(x1)
                r = ctx.continuation((y1, y2))
                r[2]
            end)

            vcat(g1.evaluate(strategies, ctx1), g2.evaluate(strategies, ctx2))
        end
    )
end

"""
    g1 ⊗ g2

Tensor product / parallel composition for open games. Equivalent to
`compose_parallel(g1, g2)`.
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
    simultaneous_game(players, action_spaces, payoffs) -> OpenGame

Build a simultaneous-move game where all players choose independently.

- `players`: vector of player names
- `action_spaces`: vector of action sets (or functions `() -> actions`)
- `payoffs`: `(a₁, a₂, ...) -> (p₁, p₂, ...)` maps joint actions to payoffs
"""
function simultaneous_game(players::Vector{String}, action_spaces, payoffs::Function)
    n = length(players)
    if n == 0
        return OpenGame(
            String[],
            _ -> payoff_lens(_ -> payoffs()),
            (_, _) -> DiagnosticInfo[]
        )
    end

    function observations(state)
        if n == 1
            return (state,)
        elseif state isa Tuple && length(state) == n
            return state
        end
        error("Simultaneous game with $n players expects a state tuple of length $n")
    end

    OpenGame(
        collect(players),
        strategies -> Lens(state -> begin
            obs = observations(state)
            actions = ntuple(i -> strategies[players[i]](obs[i]), n)
            (nothing, _ -> payoffs(actions...))
        end),
        (strategies, ctx) -> begin
            obs = observations(ctx.state)
            current_actions = ntuple(i -> strategies[players[i]](obs[i]), n)
            current_payoffs = payoffs(current_actions...)

            diagnostics = DiagnosticInfo[]
            for i in 1:n
                as = action_spaces[i] isa Function ? action_spaces[i](obs[i]) : action_spaces[i]
                current_action = current_actions[i]
                current_payoff = Float64(current_payoffs[i])
                best_payoff = -Inf
                best_action = current_action
                for alt in as
                    alt_actions = collect(current_actions)
                    alt_actions[i] = alt
                    alt_payoffs = payoffs(alt_actions...)
                    if Float64(alt_payoffs[i]) > best_payoff
                        best_payoff = Float64(alt_payoffs[i])
                        best_action = alt
                    end
                end
                push!(diagnostics, DiagnosticInfo(
                    players[i], current_payoff >= best_payoff - 1e-10,
                    current_payoff, best_payoff, best_action, current_action))
            end
            diagnostics
        end
    )
end

"""
    sequential_game(; players, action_spaces, payoffs) -> OpenGame

Build a sequential game where player i observes all previous players' actions.

- `players`: vector of player names (in move order)
- `action_spaces`: vector of action sets; `action_spaces[i]` can be a function
  of `(a₁, ..., aᵢ₋₁)` for information-dependent action spaces
- `payoffs`: `(a₁, ..., aₙ) -> (p₁, ..., pₙ)` maps joint actions to payoffs
"""
function sequential_game(; players, action_spaces, payoffs)
    n = length(players)
    if n == 0
        return OpenGame(
            String[],
            _ -> payoff_lens(_ -> payoffs()),
            (_, _) -> DiagnosticInfo[]
        )
    end
    OpenGame(
        collect(players),
        strategies -> Lens(x -> begin
            actions = Any[]
            for i in 1:n
                obs = isempty(actions) ? x : Tuple(actions)
                a = strategies[players[i]](obs)
                push!(actions, a)
            end
            (Tuple(actions), identity)
        end),
        (strategies, ctx) -> begin
            x = ctx.state
            actions = Any[]
            for i in 1:n
                obs = isempty(actions) ? x : Tuple(actions)
                a = strategies[players[i]](obs)
                push!(actions, a)
            end
            all_payoffs = payoffs(actions...)

            diagnostics = DiagnosticInfo[]
            for i in 1:n
                obs_i = i == 1 ? x : Tuple(actions[1:i-1])
                current_action = actions[i]
                current_payoff = Float64(all_payoffs[i])

                as = action_spaces[i] isa Function ? action_spaces[i](obs_i) : action_spaces[i]
                best_payoff = -Inf
                best_action = current_action
                for alt in as
                    # Recompute subsequent actions given deviation
                    alt_actions = Any[actions[1:i-1]..., alt]
                    for j in (i+1):n
                        obs_j = Tuple(alt_actions[1:j-1])
                        push!(alt_actions, strategies[players[j]](obs_j))
                    end
                    alt_payoffs = payoffs(alt_actions...)
                    if Float64(alt_payoffs[i]) > best_payoff
                        best_payoff = Float64(alt_payoffs[i])
                        best_action = alt
                    end
                end
                push!(diagnostics, DiagnosticInfo(
                    players[i], current_payoff >= best_payoff - 1e-10,
                    current_payoff, best_payoff, best_action, current_action))
            end
            diagnostics
        end
    )
end
