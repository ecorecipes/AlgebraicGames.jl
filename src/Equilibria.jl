#=
Equilibrium checking and diagnostics for open games.
=#

"""
    DiagnosticInfo

Per-player equilibrium diagnostic, recording whether the current strategy
is a best response and what the optimal deviation would be.
"""
struct DiagnosticInfo
    player::String
    is_equilibrium::Bool
    current_payoff::Float64
    optimal_payoff::Float64
    optimal_action::Any
    current_action::Any
end

"""
    check_equilibrium(game, strategies; state=nothing) -> Vector{DiagnosticInfo}

Check whether `strategies` form an equilibrium of `game`.

- `game`: an `OpenGame`
- `strategies`: `Dict{String, Function}` mapping player names to strategy functions
- `state`: initial forward input (default: `nothing` for complete games)
"""
function check_equilibrium(game::OpenGame, strategies::Dict;
                           state=nothing, continuation=(_->nothing))
    ctx = Context(state, continuation)
    game.evaluate(strategies, ctx)
end

"""
    is_nash_equilibrium(game, strategies; kwargs...) -> Bool

Check if the strategy profile is a Nash equilibrium (all players best-responding).
"""
function is_nash_equilibrium(game::OpenGame, strategies::Dict; kwargs...)
    diags = check_equilibrium(game, strategies; kwargs...)
    all(d.is_equilibrium for d in diags)
end

"""
    print_diagnostics(diagnostics; io=stdout)

Print a formatted summary of equilibrium diagnostics.
"""
function print_diagnostics(diagnostics::Vector{DiagnosticInfo}; io::IO=stdout)
    all_eq = all(d.is_equilibrium for d in diagnostics)
    println(io, "Equilibrium: ", all_eq ? "YES" : "NO")
    println(io, "-"^60)
    for d in diagnostics
        status = d.is_equilibrium ? "✓" : "✗"
        @printf(io, "  %s %-15s  action=%-10s  payoff=%8.4f",
                status, d.player, d.current_action, d.current_payoff)
        if !d.is_equilibrium
            @printf(io, "  → deviate to %-10s (payoff=%8.4f)",
                    d.optimal_action, d.optimal_payoff)
        end
        println(io)
    end
end
