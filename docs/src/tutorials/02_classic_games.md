# Classic Games and Composition
Simon Frost

## Introduction

Before tackling epidemic models, we ground the framework in classic game
theory. The **Prisoner’s Dilemma** illustrates the tension between
individual rationality and social welfare — the same tension that drives
the Price of Anarchy in epidemic games. The **Coordination Game** shows
that multiple equilibria can coexist. The **Trust Game** demonstrates
backward induction in sequential settings, the foundation for
Stackelberg leadership.

We also show how complex games are **built from primitives**: `decision`
nodes (where a player chooses), `counit` (where payoffs are computed),
and composition operators (sequential for leader-follower, parallel for
simultaneous moves).

``` julia
using Pkg; Pkg.activate(@__DIR__)
if !isfile(joinpath(@__DIR__, "Manifest.toml"))
    Pkg.develop(path=joinpath(@__DIR__, "../..")); Pkg.add("Catlab")
end
Pkg.instantiate()
```

``` julia
using AlgebraicGames
```

## Open-game primitives

The discrete examples in this chapter are built from three `OpenGame`
primitives:

- `decision(name, actions)` — a strategic node where one player observes
  input and chooses an action
- `structural(f, g)` — a non-strategic node that rewires information or
  payoffs without adding a player
- `counit(f)` — a terminal node that turns forward outputs into payoffs

``` julia
chooser = decision("chooser", [0, 1, 2])
rewire = structural(x -> 2x, r -> r / 2)
terminal = counit(x -> 10x)
```

    OpenGame(String[], AlgebraicGames.var"#counit##0#counit##1"{var"#8#9"}(var"#8#9"()), AlgebraicGames.var"#counit##2#counit##3"())

    decision players:   ["chooser"]
    structural players: String[]
    counit players:     String[]

## Composition and information flow

The composition operators encode the information structure of the game,
not just code reuse.

| Composition | Operator | Information pattern | Typical use |
|----|----|----|----|
| Parallel | `compose_parallel(g1, g2)` | players move independently from separate observations | simultaneous-move Nash games |
| Sequential | `compose_sequential(g1, g2)` | later players observe earlier outputs | trust games, Stackelberg / backward induction |
| Closure | `counit(f)` | terminates the game and computes payoffs | final payoff computation |

This is the bridge from the discrete examples here to the epidemic games
later: simultaneous distancing is modeled by **parallel** composition,
while regulation and leader-follower structure are modeled by
**sequential** composition.

## Prisoner’s Dilemma

Two suspects are interrogated separately. Each can **cooperate** (stay
silent) or **defect** (betray). Mutual cooperation yields (3, 3), but
each has a dominant strategy to defect — regardless of the other’s
choice. The unique Nash equilibrium (D, D) with payoff (1, 1) is
Pareto-dominated by (C, C).

This same tension drives the Price of Anarchy in epidemic games:
individuals under-invest in distancing because they don’t internalize
the benefit to others.

``` julia
pd = prisoners_dilemma()
```

    OpenGame(["player1", "player2"], AlgebraicGames.var"#simultaneous_game##7#simultaneous_game##8"{Vector{String}, AlgebraicGames.var"#payoffs#391"{Float64, Float64, Float64, Float64}, AlgebraicGames.var"#observations#simultaneous_game##6"{Int64}, Int64}(["player1", "player2"], AlgebraicGames.var"#payoffs#391"{Float64, Float64, Float64, Float64}(3.0, 5.0, 0.0, 1.0), AlgebraicGames.var"#observations#simultaneous_game##6"{Int64}(2), 2), AlgebraicGames.var"#simultaneous_game##15#simultaneous_game##16"{Vector{String}, Vector{Vector{Symbol}}, AlgebraicGames.var"#payoffs#391"{Float64, Float64, Float64, Float64}, AlgebraicGames.var"#observations#simultaneous_game##6"{Int64}, Int64}(["player1", "player2"], [[:C, :D], [:C, :D]], AlgebraicGames.var"#payoffs#391"{Float64, Float64, Float64, Float64}(3.0, 5.0, 0.0, 1.0), AlgebraicGames.var"#observations#simultaneous_game##6"{Int64}(2), 2))

    (D,D) — the Nash equilibrium:
    Equilibrium: YES
    ------------------------------------------------------------
      ✓ player1          action=D           payoff=  1.0000
      ✓ player2          action=D           payoff=  1.0000

    (C,C) — socially optimal but NOT stable:
    Equilibrium: NO
    ------------------------------------------------------------
      ✗ player1          action=C           payoff=  3.0000  → deviate to D          (payoff=  5.0000)
      ✗ player2          action=C           payoff=  3.0000  → deviate to D          (payoff=  5.0000)

## Coordination Game

Two friends must independently choose where to meet. They prefer being
together (payoff 2 at A, 1 at B) over apart (0). Unlike the PD, there
are **two** pure Nash equilibria — the challenge is coordinating on one.

``` julia
cg = coordination_game()
for (a1, a2) in [(:A,:A), (:A,:B), (:B,:A), (:B,:B)]
    ne = is_nash_equilibrium(cg, Dict("player1"=>_->a1, "player2"=>_->a2); state=(nothing, nothing))
    println("($a1, $a2): Nash = $ne")
end
```

    (A, A): Nash = true
    (A, B): Nash = false
    (B, A): Nash = false
    (B, B): Nash = true

## Trust Game

An **investor** sends amount $x$ from endowment 10; the amount triples;
a **trustee** returns $y \leq 3x$. By backward induction, the trustee
keeps everything ($y^* = 0$), so the investor sends nothing ($x^* = 0$).
This sequential structure is the foundation for Stackelberg games.

``` julia
tg = trust_game(endowment=10.0, multiplier=3.0, granularity=2.0)
```

    OpenGame(["investor", "trustee"], AlgebraicGames.var"#65#66"{Vector{String}, Int64}(["investor", "trustee"], 2), AlgebraicGames.var"#69#70"{Vector{String}, Vector{Any}, AlgebraicGames.var"#payoffs#396"{Float64, Float64}, Int64}(["investor", "trustee"], Any[[0.0, 2.0, 4.0, 6.0, 8.0, 10.0], AlgebraicGames.var"#return_actions#395"{Float64, Float64}(3.0, 2.0)], AlgebraicGames.var"#payoffs#396"{Float64, Float64}(10.0, 3.0), 2))

    SPE (0, 0) — trust breakdown:
    Equilibrium: YES
    ------------------------------------------------------------
      ✓ investor         action=0.0         payoff= 10.0000
      ✓ trustee          action=0.0         payoff=  0.0000

## Building Games from Primitives

### Public Goods Game (simultaneous)

Two players contribute to a public good (multiplier 1.5, shared
equally). Free-riding (0, 0) is the Nash equilibrium — another instance
of the PD structure.

``` julia
alice = decision("Alice", [0, 1, 2, 3])
bob = decision("Bob", [0, 1, 2, 3])
payoffs(a, b) = (1.5(a+b)/2 - a, 1.5(a+b)/2 - b)
game = compose_sequential(compose_parallel(alice, bob), counit(actions -> payoffs(actions...)))
```

    OpenGame(["Alice", "Bob"], AlgebraicGames.var"#compose_sequential##0#compose_sequential##1"{OpenGame, OpenGame}(OpenGame(["Alice", "Bob"], AlgebraicGames.var"#compose_parallel##0#compose_parallel##1"{OpenGame, OpenGame}(OpenGame(["Alice"], AlgebraicGames.var"#decision##2#decision##3"{String}("Alice"), AlgebraicGames.var"#decision##6#decision##7"{String, AlgebraicGames.var"#decision##0#decision##1"{Vector{Int64}}}("Alice", AlgebraicGames.var"#decision##0#decision##1"{Vector{Int64}}([0, 1, 2, 3]))), OpenGame(["Bob"], AlgebraicGames.var"#decision##2#decision##3"{String}("Bob"), AlgebraicGames.var"#decision##6#decision##7"{String, AlgebraicGames.var"#decision##0#decision##1"{Vector{Int64}}}("Bob", AlgebraicGames.var"#decision##0#decision##1"{Vector{Int64}}([0, 1, 2, 3])))), AlgebraicGames.var"#compose_parallel##2#compose_parallel##3"{OpenGame, OpenGame}(OpenGame(["Alice"], AlgebraicGames.var"#decision##2#decision##3"{String}("Alice"), AlgebraicGames.var"#decision##6#decision##7"{String, AlgebraicGames.var"#decision##0#decision##1"{Vector{Int64}}}("Alice", AlgebraicGames.var"#decision##0#decision##1"{Vector{Int64}}([0, 1, 2, 3]))), OpenGame(["Bob"], AlgebraicGames.var"#decision##2#decision##3"{String}("Bob"), AlgebraicGames.var"#decision##6#decision##7"{String, AlgebraicGames.var"#decision##0#decision##1"{Vector{Int64}}}("Bob", AlgebraicGames.var"#decision##0#decision##1"{Vector{Int64}}([0, 1, 2, 3]))))), OpenGame(String[], AlgebraicGames.var"#counit##0#counit##1"{var"#35#36"}(var"#35#36"()), AlgebraicGames.var"#counit##2#counit##3"())), AlgebraicGames.var"#compose_sequential##2#compose_sequential##3"{OpenGame, OpenGame}(OpenGame(["Alice", "Bob"], AlgebraicGames.var"#compose_parallel##0#compose_parallel##1"{OpenGame, OpenGame}(OpenGame(["Alice"], AlgebraicGames.var"#decision##2#decision##3"{String}("Alice"), AlgebraicGames.var"#decision##6#decision##7"{String, AlgebraicGames.var"#decision##0#decision##1"{Vector{Int64}}}("Alice", AlgebraicGames.var"#decision##0#decision##1"{Vector{Int64}}([0, 1, 2, 3]))), OpenGame(["Bob"], AlgebraicGames.var"#decision##2#decision##3"{String}("Bob"), AlgebraicGames.var"#decision##6#decision##7"{String, AlgebraicGames.var"#decision##0#decision##1"{Vector{Int64}}}("Bob", AlgebraicGames.var"#decision##0#decision##1"{Vector{Int64}}([0, 1, 2, 3])))), AlgebraicGames.var"#compose_parallel##2#compose_parallel##3"{OpenGame, OpenGame}(OpenGame(["Alice"], AlgebraicGames.var"#decision##2#decision##3"{String}("Alice"), AlgebraicGames.var"#decision##6#decision##7"{String, AlgebraicGames.var"#decision##0#decision##1"{Vector{Int64}}}("Alice", AlgebraicGames.var"#decision##0#decision##1"{Vector{Int64}}([0, 1, 2, 3]))), OpenGame(["Bob"], AlgebraicGames.var"#decision##2#decision##3"{String}("Bob"), AlgebraicGames.var"#decision##6#decision##7"{String, AlgebraicGames.var"#decision##0#decision##1"{Vector{Int64}}}("Bob", AlgebraicGames.var"#decision##0#decision##1"{Vector{Int64}}([0, 1, 2, 3]))))), OpenGame(String[], AlgebraicGames.var"#counit##0#counit##1"{var"#35#36"}(var"#35#36"()), AlgebraicGames.var"#counit##2#counit##3"())))

    Public Goods (0,0) — free-riding:
    Equilibrium: YES
    ------------------------------------------------------------
      ✓ Alice            action=0           payoff=  0.0000
      ✓ Bob              action=0           payoff=  0.0000

The convenience constructor `simultaneous_game` now handles any number
of players, so the same idea scales directly to 3-way or
multi-population examples.

``` julia
pg3 = simultaneous_game(
    ["Alice", "Bob", "Carol"],
    [[0, 1], [0, 1], [0, 1]],
    (a, b, c) -> begin
        total = a + b + c
        benefit = 0.8 * total
        (benefit - a, benefit - b, benefit - c)
    end)
```

    OpenGame(["Alice", "Bob", "Carol"], AlgebraicGames.var"#simultaneous_game##7#simultaneous_game##8"{Vector{String}, var"#44#45", AlgebraicGames.var"#observations#simultaneous_game##6"{Int64}, Int64}(["Alice", "Bob", "Carol"], var"#44#45"(), AlgebraicGames.var"#observations#simultaneous_game##6"{Int64}(3), 3), AlgebraicGames.var"#simultaneous_game##15#simultaneous_game##16"{Vector{String}, Vector{Vector{Int64}}, var"#44#45", AlgebraicGames.var"#observations#simultaneous_game##6"{Int64}, Int64}(["Alice", "Bob", "Carol"], [[0, 1], [0, 1], [0, 1]], var"#44#45"(), AlgebraicGames.var"#observations#simultaneous_game##6"{Int64}(3), 3))

    Three-player Public Goods (0,0,0) — still an equilibrium:
    Equilibrium: YES
    ------------------------------------------------------------
      ✓ Alice            action=0           payoff=  0.0000
      ✓ Bob              action=0           payoff=  0.0000
      ✓ Carol            action=0           payoff=  0.0000

### Ultimatum Game (sequential)

Player 1 proposes a split of 5; player 2 accepts or rejects. The SPE:
propose 0, accept.

``` julia
ug = sequential_game(
    players=["proposer", "responder"],
    action_spaces=[[0, 1, 2, 3, 4, 5], _ -> [:accept, :reject]],
    payoffs=(p, r) -> r == :accept ? (5.0-p, Float64(p)) : (0.0, 0.0))
```

    OpenGame(["proposer", "responder"], AlgebraicGames.var"#65#66"{Vector{String}, Int64}(["proposer", "responder"], 2), AlgebraicGames.var"#69#70"{Vector{String}, Vector{Any}, var"#59#60", Int64}(["proposer", "responder"], Any[[0, 1, 2, 3, 4, 5], var"#57#58"()], var"#59#60"(), 2))

    Ultimatum SPE:
    Equilibrium: YES
    ------------------------------------------------------------
      ✓ proposer         action=0           payoff=  5.0000
      ✓ responder        action=accept      payoff=  0.0000

### Battle of the Sexes

Alice prefers opera, Bob prefers football, but both prefer togetherness.
Two Nash equilibria.

``` julia
bos = simultaneous_game(["Alice", "Bob"], [[:Opera, :Football], [:Opera, :Football]],
    (a, b) -> a == b == :Opera ? (3.0, 2.0) : a == b == :Football ? (2.0, 3.0) : (0.0, 0.0))
for (a, b) in [(:Opera,:Opera), (:Football,:Football), (:Opera,:Football)]
    ne = is_nash_equilibrium(bos, Dict("Alice"=>_->a, "Bob"=>_->b); state=(nothing, nothing))
    println("($a, $b): Nash = $ne")
end
```

    (Opera, Opera): Nash = true
    (Football, Football): Nash = true
    (Opera, Football): Nash = false

## Summary

| Game | Type | Equilibria | Epidemic analogue |
|----|----|----|----|
| Prisoner’s Dilemma | Simultaneous | (D,D) — dominant | Nash MFG under-distancing |
| Coordination | Simultaneous | (A,A) and (B,B) | Multiple stable distancing levels |
| Trust Game | Sequential | (0,0) — backward induction | Stackelberg policy design |
| Public Goods | Simultaneous | (0,0) — free-riding | Vaccination free-riding |

The composition operators connect discrete games to continuous epidemic
games: **parallel** composition models simultaneous distancing,
**sequential** composition models Stackelberg regulation, and `counit`
closes the game by turning actions into payoffs.
