# Optimal Control with JuMP: Lockdown, Vaccination, Flattening
Simon Frost

``` julia
using Pkg; Pkg.activate(@__DIR__)
if !isfile(joinpath(@__DIR__, "Manifest.toml"))
    Pkg.develop(path=joinpath(@__DIR__, "../..")); Pkg.add(["Catlab", "Plots", "JuMP", "Ipopt"])
end
Pkg.instantiate()
```

``` julia
using AlgebraicGames
using JuMP, Ipopt, Plots, Printf
```

These single-planner problems correspond to the
[EpiPolicies](https://github.com/epirecipes/EpiPolicies) examples. One
decision maker, no strategic interaction — pure optimal control solved
via JuMP/Ipopt.

``` julia
β = 0.5; γ = 0.25; S0 = 0.99; I0 = 0.01
T_end = 100.0; N = 1000; Δt = T_end / N
ts = collect(range(0.0, T_end, length=N+1));
```

## Lockdown — Minimize Final Size

$\min C(T)$ subject to $\int v(t) dt \leq v_{\text{total}}$,
$v(t) \leq v_{\max}$.

``` julia
v_max = 0.5; v_total = 10.0
m1 = Model(Ipopt.Optimizer); set_silent(m1)
@variable(m1, 0<=mS[1:N+1]<=1); @variable(m1, 0<=mI[1:N+1]<=1)
@variable(m1, 0<=mC[1:N+1]<=1); @variable(m1, 0<=v[1:N+1]<=v_max)
@constraint(m1, mS[1]==S0); @constraint(m1, mI[1]==I0); @constraint(m1, mC[1]==0)
@constraint(m1, [t=1:N], mS[t+1]==mS[t]-β*(1-v[t])*mS[t]*mI[t]*Δt)
@constraint(m1, [t=1:N], mI[t+1]==mI[t]+(β*(1-v[t])*mS[t]*mI[t]-γ*mI[t])*Δt)
@constraint(m1, [t=1:N], mC[t+1]==mC[t]+β*(1-v[t])*mS[t]*mI[t]*Δt)
@constraint(m1, sum(v[t]*Δt for t in 1:N) <= v_total)
@objective(m1, Min, mC[N+1])
optimize!(m1)
@printf("Lockdown: C(T)=%.4f, peak I=%.4f\n", value(mC[N+1]), maximum(value.(mI)))
```


    ******************************************************************************
    This program contains Ipopt, a library for large-scale nonlinear optimization.
     Ipopt is released as open source code under the Eclipse Public License (EPL).
             For more information visit https://github.com/coin-or/Ipopt
    ******************************************************************************

    Lockdown: C(T)=0.5945, peak I=0.1406

``` julia
p1 = plot(ts, value.(mI), label="I(t)", lw=2)
p2 = plot(ts, value.(v), label="v(t)", lw=2, color=:purple, fill=0, alpha=0.3)
xlabel!(p1, "Time"); ylabel!(p1, "Infected"); title!(p1, "Lockdown (bang-bang)")
xlabel!(p2, "Time"); ylabel!(p2, "Lockdown"); title!(p2, "Optimal Policy")
plot(p1, p2, layout=(2,1), size=(700,400))
```

![](05_optimal_control_files/figure-commonmark/cell-6-output-1.svg)

## Vaccination — Minimize Final Size

$\min C(T)$ subject to $\int v(t) S(t) dt \leq v_{\text{total}}$.

``` julia
vax_max = 0.05; vax_total = 0.5
m2 = Model(Ipopt.Optimizer); set_silent(m2)
@variable(m2, 0<=vS[1:N+1]<=1); @variable(m2, 0<=vI[1:N+1]<=1)
@variable(m2, 0<=vC[1:N+1]<=1); @variable(m2, 0<=vv[1:N+1]<=vax_max)
@constraint(m2, vS[1]==S0); @constraint(m2, vI[1]==I0); @constraint(m2, vC[1]==0)
@constraint(m2, [t=1:N], vS[t+1]==vS[t]-β*vS[t]*vI[t]*Δt-vv[t]*vS[t]*Δt)
@constraint(m2, [t=1:N], vI[t+1]==vI[t]+(β*vS[t]*vI[t]-γ*vI[t])*Δt)
@constraint(m2, [t=1:N], vC[t+1]==vC[t]+β*vS[t]*vI[t]*Δt)
@constraint(m2, sum(vv[t]*vS[t]*Δt for t in 1:N) <= vax_total)
@objective(m2, Min, vC[N+1])
optimize!(m2)
@printf("Vaccination: C(T)=%.4f, peak I=%.4f\n", value(vC[N+1]), maximum(value.(vI)))
```

    Vaccination: C(T)=0.1843, peak I=0.0346

``` julia
p1 = plot(ts, value.(vI), label="I(t)", lw=2)
p2 = plot(ts, value.(vv), label="v(t)", lw=2, color=:green, fill=0, alpha=0.3)
xlabel!(p1, "Time"); title!(p1, "Vaccination"); xlabel!(p2, "Time"); title!(p2, "Policy")
plot(p1, p2, layout=(2,1), size=(700,400))
```

![](05_optimal_control_files/figure-commonmark/cell-8-output-1.svg)

## Flattening the Curve — Capacity Constraint

$\min \int v(t) dt$ subject to $I(t) \leq I_{\max}$.

``` julia
I_max = 0.1
m3 = Model(Ipopt.Optimizer); set_silent(m3)
@variable(m3, 0<=fS[1:N+1]<=1); @variable(m3, 0<=fI[1:N+1]<=1)
@variable(m3, 0<=fv[1:N+1]<=v_max)
@constraint(m3, fS[1]==S0); @constraint(m3, fI[1]==I0)
@constraint(m3, [t=1:N], fS[t+1]==fS[t]-β*(1-fv[t])*fS[t]*fI[t]*Δt)
@constraint(m3, [t=1:N], fI[t+1]==fI[t]+(β*(1-fv[t])*fS[t]*fI[t]-γ*fI[t])*Δt)
@constraint(m3, [t=1:N+1], fI[t]<=I_max)
@objective(m3, Min, sum(fv[t]*Δt for t in 1:N))
optimize!(m3)
@printf("Flattening: cost=%.4f, peak I=%.4f\n", objective_value(m3), maximum(value.(fI)))
```

    Flattening: cost=2.3631, peak I=0.1000

``` julia
p1 = plot(ts, value.(fI), label="I(t)", lw=2, color=:red)
hline!(p1, [I_max], label="I_max", ls=:dash, color=:black)
p2 = plot(ts, value.(fv), label="v(t)", lw=2, color=:purple, fill=0, alpha=0.3)
xlabel!(p1, "Time"); title!(p1, "Flattening the Curve")
xlabel!(p2, "Time"); title!(p2, "Intervention")
plot(p1, p2, layout=(2,1), size=(700,400))
```

![](05_optimal_control_files/figure-commonmark/cell-10-output-1.svg)

## Comparison

``` julia
plot(ts, value.(mI), label="Lockdown", lw=2, color=:purple)
plot!(ts, value.(vI), label="Vaccination", lw=2, color=:green)
plot!(ts, value.(fI), label="Flatten", lw=2, color=:orange)
hline!([I_max], label="I_max", ls=:dash, color=:black, alpha=0.5)
xlabel!("Time"); ylabel!("Infected"); title!("Three Optimal Control Strategies")
```

![](05_optimal_control_files/figure-commonmark/cell-11-output-1.svg)

These are the degenerate case of the game framework: one player, no
strategic interaction, pure optimization.
