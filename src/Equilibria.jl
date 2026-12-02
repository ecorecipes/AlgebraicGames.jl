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
