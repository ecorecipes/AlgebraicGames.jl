# Epidemic Games: Nash, Social Optimum, and Stackelberg
Simon Frost

``` julia
using Pkg; Pkg.activate(@__DIR__)
if !isfile(joinpath(@__DIR__, "Manifest.toml"))
    Pkg.develop(path=joinpath(@__DIR__, "../..")); Pkg.add(["Catlab", "Plots"])
end
Pkg.instantiate()
```

``` julia
using AlgebraicGames
using Plots
using Printf
```

## The Game Schema

One schema serves all three equilibrium concepts.

``` julia
game = NashNPIGameNet(β=0.5, γ=0.25, c_I=1.0, c_u=2.0)
show(stdout, MIME"text/plain"(), game)
```

    GameNet with 3 states, 2 transitions, 1 players, 1 decisions, 2 costs
      States: S, I, R
      infection: S + I → I + I  [rate=0.5 × (1-u)]
      recovery: I → R  [rate=0.25]
      Player :individual
        Decision :u ∈ [0.0, 1.0] modifies infection
        Cost :infection_cost = 1.0·linear_state(I)
        Cost :distancing_cost = 2.0·quadratic_control(u)

``` julia
init = Dict(:S => 0.99, :I => 0.01, :R => 0.0)
T_val = 100.0; Δt_val = 0.1
N = round(Int, T_val / Δt_val)
ts = range(0.0, T_val, length=N+1);
```

## Nash Equilibrium

Individuals optimize selfishly. FOC:
$c_u \cdot u = \beta \cdot m_I \cdot (J_I - J_S)$.

``` julia
nash_prob = acset_to_mfg_problem(game, init; T=T_val, Δt=Δt_val, type=:nash, player=:individual)
nash_sol = solve_nash_mfg(nash_prob; maxiter=300, tol=1e-5)
@printf("Nash: cost=%.4f, peak I=%.4f\n", nash_sol.cost, maximum(m[2] for m in nash_sol.m_traj))
```

    Nash: cost=3.1760, peak I=0.1473

## Social Optimum

Planner internalizes the externality. FOC:
$c_u \cdot u = \beta \cdot m_S \cdot m_I \cdot (\lambda_I - \lambda_S)$.

The extra $m_S$ factor means the planner accounts for the benefit to ALL
susceptibles.

``` julia
so_prob = acset_to_mfg_problem(game, init; T=T_val, Δt=Δt_val, type=:social_optimum)
so_sol = solve_social_optimum(so_prob; maxiter=300, tol=1e-5)
@printf("SO:   cost=%.4f, peak I=%.4f\n", so_sol.cost, maximum(m[2] for m in so_sol.m_traj))
```

    SO:   cost=3.1662, peak I=0.1462

## Stackelberg: Add a Leader

``` julia
stack_game = StackelbergNPIGameNet(β=0.5, γ=0.25, c_I=1.0, c_u=2.0, c_inf=5.0, c_lam=0.5)
eg = to_epi_game_net(stack_game); eg.initial = init
stack_prob = to_stackelberg(eg; leader=:regulator, T=T_val, Δt=Δt_val)
stack_result = solve_stackelberg_mfg(stack_prob; maxiter=30, tol=1e-2, lr=0.005)
@printf("Stackelberg: follower cost=%.4f\n", stack_result.follower.cost)
```

    Stackelberg: follower cost=3.1735

## Welfare Hierarchy

``` julia
metrics = welfare_metrics(nash=nash_sol, social_optimum=so_sol, stackelberg=stack_result.follower)
println("=" ^ 50)
@printf("  SO cost:     %.4f\n", so_sol.cost)
@printf("  Stack cost:  %.4f\n", stack_result.follower.cost)
@printf("  Nash cost:   %.4f\n", nash_sol.cost)
println("-" ^ 50)
@printf("  PoA (Nash/SO):      %.4f\n", metrics.PoA)
@printf("  VoR (Nash/Stack):   %.4f\n", metrics.VoR)
@printf("  PoS (Stack/SO):     %.4f\n", metrics.PoS)
println("=" ^ 50)
```

    ==================================================
      SO cost:     3.1662
      Stack cost:  3.1735
      Nash cost:   3.1760
    --------------------------------------------------
      PoA (Nash/SO):      1.0031
      VoR (Nash/Stack):   1.0008
      PoS (Stack/SO):     1.0023
    ==================================================

## Trajectory Comparison

``` julia
I_nash = [m[2] for m in nash_sol.m_traj]
I_so = [m[2] for m in so_sol.m_traj]
I_stack = [m[2] for m in stack_result.follower.m_traj]

p1 = plot(ts, I_nash, label="Nash", lw=2, color=:red, ls=:dot)
plot!(p1, ts, I_stack, label="Stackelberg", lw=2, color=:blue)
plot!(p1, ts, I_so, label="Social Optimum", lw=2, color=:green, ls=:dash)
xlabel!(p1, "Time"); ylabel!(p1, "Infected"); title!(p1, "SO ≤ Stackelberg ≤ Nash")

ts_c = ts[1:N]
u_nash = [u[1] for u in nash_sol.u_traj]
u_so = [u[1] for u in so_sol.u_traj]
u_stack = [u[1] for u in stack_result.follower.u_traj]
λ_stack = [λ[1] for λ in stack_result.λ_traj]

p2 = plot(ts_c, u_nash, label="Nash u", lw=2, color=:red, ls=:dot)
plot!(p2, ts_c, u_so, label="SO u", lw=2, color=:green, ls=:dash)
plot!(p2, ts_c, u_stack, label="Stack u", lw=2, color=:blue)
plot!(p2, ts_c, λ_stack, label="Stack λ", lw=2, color=:purple)
xlabel!(p2, "Time"); ylabel!(p2, "Control"); title!(p2, "Substitution effect")

plot(p1, p2, layout=(2, 1), size=(700, 500))
```

![](04_epidemic_games_files/figure-commonmark/cell-10-output-1.svg)

## The Lens Interpretation

The forward-backward sweep IS a lens: forward maps $m(0) \to m(T)$,
backward maps $J(T) \to J(0)$.

``` julia
lens = mfg_as_lens(nash_prob, nash_sol.u_traj)
m_final, back = lens.run(nash_prob.m0)
@printf("Forward:  m(0)=%s → m(T)=%s\n", round.(nash_prob.m0, digits=2), round.(m_final, digits=4))
@printf("S+I+R = %.6f (conservation ✓)\n", sum(m_final))

# Lens composition = time concatenation
double = compose_seq(lens, lens)
m2, _ = double.run(nash_prob.m0)
@printf("Double horizon: m(2T)=%s\n", round.(m2, digits=4))
```

    Forward:  m(0)=[0.99, 0.01, 0.0] → m(T)=[0.2252, 0.0, 0.7748]
    S+I+R = 1.000000 (conservation ✓)
    Double horizon: m(2T)=[0.2252, 0.0, 0.7748]

## Schema Comparison

``` julia
println("Nash:       ", np(game), " player,  ", nd(game), " decision, ", nk(game), " costs")
println("Stackelberg: ", np(stack_game), " players, ", nd(stack_game), " decisions, ", nk(stack_game), " costs")
println("\nComposition = add_player!(:regulator) + add_decision!(:λ) + add_control_link! + add_cost!")
```

    Nash:       1 player,  1 decision, 2 costs
    Stackelberg: 2 players, 2 decisions, 4 costs

    Composition = add_player!(:regulator) + add_decision!(:λ) + add_control_link! + add_cost!
