#=
Classic game theory examples built using the compositional framework.
=#

"""
    prisoners_dilemma(; R=3, T=5, S=0, P=1) -> OpenGame

The Prisoner's Dilemma as a simultaneous game.
Actions: `:C` (cooperate), `:D` (defect).
Payoff matrix: (R,R) for (C,C), (S,T) for (C,D), (T,S) for (D,C), (P,P) for (D,D).

Dominant strategy: (D, D). Nash equilibrium payoff: (P, P).
"""
function prisoners_dilemma(; R = 3.0, T = 5.0, S = 0.0, P = 1.0)
    function payoffs(a1, a2)
        return if a1 == :C && a2 == :C
            (R, R)
        elseif a1 == :C && a2 == :D
            (S, T)
        elseif a1 == :D && a2 == :C
            (T, S)
        else
            (P, P)
        end
    end
    return simultaneous_game(["player1", "player2"], [[:C, :D], [:C, :D]], payoffs)
end

"""
    coordination_game(; H=2, L=1, M=0) -> OpenGame

A coordination game where players benefit from choosing the same action.
Actions: `:A`, `:B`.
Payoffs: (H,H) for matching on A, (L,L) for matching on B, (M,M) for mismatch.

Two pure Nash equilibria: (A,A) and (B,B).
"""
function coordination_game(; H = 2.0, L = 1.0, M = 0.0)
    function payoffs(a1, a2)
        return if a1 == a2
            a1 == :A ? (H, H) : (L, L)
        else
            (M, M)
        end
    end
    return simultaneous_game(["player1", "player2"], [[:A, :B], [:A, :B]], payoffs)
end

"""
    trust_game(; endowment=10, multiplier=3, granularity=1) -> OpenGame

The Trust Game (Investment Game) as a sequential game.

Player 1 (investor) sends `x ∈ {0, granularity, ..., endowment}`.
Player 2 (trustee) returns `y ∈ {0, granularity, ..., multiplier*x}`.
Payoffs: investor = endowment - x + y, trustee = multiplier*x - y.

Subgame perfect equilibrium: (x=0, y=0) — no trust, no cooperation.
Social optimum: x = endowment, y = endowment (full trust with fair return).
"""
function trust_game(; endowment = 10.0, multiplier = 3.0, granularity = 1.0)
    invest_actions = collect(0.0:granularity:endowment)
    return_actions(obs) = begin
        x = obs isa Tuple ? obs[1] : obs
        collect(0.0:granularity:(multiplier * x))
    end
    function payoffs(x, y)
        return (endowment - x + y, multiplier * x - y)
    end
    return sequential_game(;
        players = ["investor", "trustee"],
        action_spaces = [invest_actions, return_actions],
        payoffs = payoffs
    )
end
