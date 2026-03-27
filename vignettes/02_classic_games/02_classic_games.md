# Classic Games and Composition
Simon Frost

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

## Built-in Examples

### Prisoner’s Dilemma

``` julia
pd = prisoners_dilemma()
strat_dd = Dict("player1" => _ -> :D, "player2" => _ -> :D)
strat_cc = Dict("player1" => _ -> :C, "player2" => _ -> :C)

println("(D,D):")
print_diagnostics(check_equilibrium(pd, strat_dd; state=(nothing, nothing)))
println("\n(C,C):")
print_diagnostics(check_equilibrium(pd, strat_cc; state=(nothing, nothing)))
```

    (D,D):
    Equilibrium: YES
    ------------------------------------------------------------
      ✓ player1          action=D           payoff=  1.0000
      ✓ player2          action=D           payoff=  1.0000

    (C,C):
    Equilibrium: NO
    ------------------------------------------------------------
      ✗ player1          action=C           payoff=  3.0000  → deviate to D          (payoff=  5.0000)
      ✗ player2          action=C           payoff=  3.0000  → deviate to D          (payoff=  5.0000)

### Coordination Game

``` julia
cg = coordination_game()
for (a1, a2) in [(:A,:A), (:A,:B), (:B,:A), (:B,:B)]
    strat = Dict("player1" => _ -> a1, "player2" => _ -> a2)
    ne = is_nash_equilibrium(cg, strat; state=(nothing, nothing))
    println("($a1, $a2): Nash = $ne")
end
```

    (A, A): Nash = true
    (A, B): Nash = false
    (B, A): Nash = false
    (B, B): Nash = true

### Trust Game

``` julia
tg = trust_game(endowment=10.0, multiplier=3.0, granularity=2.0)
strat_spe = Dict("investor" => _ -> 0.0, "trustee" => _ -> 0.0)
println("SPE (0, 0):")
print_diagnostics(check_equilibrium(tg, strat_spe; state=nothing))
```

    SPE (0, 0):
    Equilibrium: YES
    ------------------------------------------------------------
      ✓ investor         action=0.0         payoff= 10.0000
      ✓ trustee          action=0.0         payoff=  0.0000

## Building Games from Primitives

Games are built compositionally from `decision` nodes via
`compose_parallel` (simultaneous) and `compose_sequential` (sequential),
closed by `counit` (payoff).

### Public Goods Game (simultaneous)

``` julia
alice = decision("Alice", [0, 1, 2, 3])
bob = decision("Bob", [0, 1, 2, 3])

payoffs(a, b) = (1.5(a+b)/2 - a, 1.5(a+b)/2 - b)

game = compose_sequential(
    compose_parallel(alice, bob),
    counit(actions -> payoffs(actions...))
)

strat_00 = Dict("Alice" => _ -> 0, "Bob" => _ -> 0)
println("Public Goods (0,0) — free-riding equilibrium:")
print_diagnostics(check_equilibrium(game, strat_00; state=(nothing, nothing)))
```

    Public Goods (0,0) — free-riding equilibrium:
    Equilibrium: YES
    ------------------------------------------------------------
      ✓ Alice            action=0           payoff=  0.0000
      ✓ Bob              action=0           payoff=  0.0000

### Ultimatum Game (sequential)

``` julia
ug = sequential_game(
    players=["proposer", "responder"],
    action_spaces=[[0, 1, 2, 3, 4, 5], _ -> [:accept, :reject]],
    payoffs=(p, r) -> r == :accept ? (5.0-p, Float64(p)) : (0.0, 0.0)
)

strat_spe = Dict("proposer" => _ -> 0, "responder" => _ -> :accept)
println("Ultimatum SPE (0, accept):")
print_diagnostics(check_equilibrium(ug, strat_spe; state=nothing))
```

    Ultimatum SPE (0, accept):
    Equilibrium: YES
    ------------------------------------------------------------
      ✓ proposer         action=0           payoff=  5.0000
      ✓ responder        action=accept      payoff=  0.0000

### Battle of the Sexes (via `simultaneous_game`)

``` julia
bos = simultaneous_game(
    ["Alice", "Bob"],
    [[:Opera, :Football], [:Opera, :Football]],
    (a, b) -> a == b == :Opera ? (3.0, 2.0) :
              a == b == :Football ? (2.0, 3.0) : (0.0, 0.0)
)
for (a, b) in [(:Opera,:Opera), (:Football,:Football), (:Opera,:Football)]
    ne = is_nash_equilibrium(bos, Dict("Alice"=>_->a, "Bob"=>_->b); state=(nothing, nothing))
    println("($a, $b): Nash = $ne")
end
```

    (Opera, Opera): Nash = true
    (Football, Football): Nash = true
    (Opera, Football): Nash = false

## Summary

| Composition | Operator | Information | Models |
|----|----|----|----|
| Parallel | `compose_parallel` | Independent | PD, coordination, public goods |
| Sequential | `compose_sequential` | Player 2 sees Player 1 | Trust, ultimatum, Stackelberg |
| Counit | `counit(f)` | Terminal | Converts actions → payoffs |
