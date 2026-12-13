# Validation: Forward-Backward Sweep vs JuMP for Nash and Social Optimum
Simon Frost

## Introduction

The AlgebraicGames framework provides two independent solution methods
for the same problem:

1.  **Indirect** (Pontryagin’s Maximum Principle): derive costate
    equations analytically from the game schema, then solve via damped
    forward-backward sweep. This is what `solve_nash_mfg` and
    `solve_social_optimum` implement.

2.  **Direct** (NLP transcription): discretize all variables and let
    Ipopt solve the resulting nonlinear program. This requires no
    analytical derivation — the optimizer finds the solution
    numerically.

If both methods agree, we have high confidence that the
automatically-generated costate equations and FOCs are correct. This
vignette validates agreement for **Nash** and **Social Optimum**, and
includes the corresponding **Stackelberg MPEC benchmark** from the same
schema.

**Why this matters**: the indirect method is fast and exploits
structure, but requires correctly derived costates. A sign error in the
costate equation (which we found and fixed during development) would
give a wrong answer silently. The direct method is a “black box” that
serves as ground truth.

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

## Shared Setup

We use quadratic costs throughout, ensuring smooth interior solutions
for accurate numerical comparison.

``` julia
game = NashNPIGameNet(β=0.5, γ=0.25, c_I=5.0, c_u=0.5)
init = Dict(:S=>0.99, :I=>0.01, :R=>0.0)
β_v=0.5; γ_v=0.25; c_I_v=5.0; c_u_v=0.5
T=50.0; N=250; Δt=T/N; ts=collect(range(0.0,T,length=N+1))
JI = [(c_I_v/γ_v)*(1-exp(-γ_v*(T-ts[t]))) for t in 1:N+1];
```

## Social Optimum

### Indirect (FB sweep from schema)

``` julia
so_fb = solve_social_optimum(
    acset_to_mfg_problem(game, init; T=T, Δt=Δt, type=:social_optimum);
    maxiter=1000, tol=1e-5, damping=0.1)
```

    MFGSolution([[0.99, 0.01, 0.0], [0.9898513182383806, 0.009648681761619472, 0.0005], [0.9897003619885629, 0.009317203923356127, 0.0009824340880809736], [0.989547609726738, 0.009004095989013236, 0.00144829428424878], [0.9893934784466564, 0.008708022469644265, 0.0018984990836994418], [0.9892383315806433, 0.008427768212175031, 0.002333900207181655], [0.9890824858393285, 0.008162225542881119, 0.0027552886177904063], [0.9889262171121633, 0.007910382992902172, 0.0031633998949344624], [0.9887697655690536, 0.007671315386366839, 0.003558919044579571], [0.9886133400806546, 0.007444175105447507, 0.003942484813897913]  …  [0.9466818017000993, 0.009772919001495305, 0.043545279298404294], [0.94583495128953, 0.010131123461989888, 0.04403392524847906], [0.9449489367028464, 0.010510581875573922, 0.04454048142157855], [0.944021037405559, 0.010912952079082622, 0.04506601051535725], [0.9430482893528707, 0.011340052527816807, 0.04561165811931138], [0.9420274584472247, 0.011793880807071902, 0.04617866074570222], [0.9409550106060851, 0.012276634607857894, 0.046768354786055816], [0.9398270779467205, 0.012790735536829653, 0.04738218651644871], [0.938639420514877, 0.013338856191831634, 0.04802172329329019], [0.9373873828902538, 0.013923951006863264, 0.04868866610288178]], [[5.475123215351605, 89.01425531495235, 0.0], [5.46223132282495, 91.30311363664578, 0.0], [5.448787287429455, 93.60410496888338, 0.0], [5.434822168465826, 95.91651539117578, 0.0], [5.420364701953334, 98.23962515679726, 0.0], [5.40544151559158, 100.57270878561431, 0.0], [5.390077321848201, 102.91503537686108, 0.0], [5.374295090012268, 105.26586891645238, 0.0], [5.358116199857301, 107.62446857963408, 0.0], [5.341560579182874, 109.99008902965949, 0.0]  …  [0.03950049802195111, 10.516760120110593, 0.0], [0.031313987818885836, 9.182895107633959, 0.0], [0.023945908080941547, 7.889490612171823, 0.0], [0.017445836786231086, 6.636952367705528, 0.0], [0.011867293801712642, 5.42566578037036, 0.0], [0.007268131584776374, 4.255995356779534, 0.0], [0.0037109723043657126, 3.1282841101984085, 0.0], [0.0012636978224102552, 2.0428529425398345, 0.0], [0.0, 1.0, 0.0], [0.0, 0.0, 0.0]], [[0.8498164024045746], [0.8419432127791363], [0.8343473760143221], [0.8270127976693684], [0.8199245856280919], [0.8130689609230181], [0.8064331548164955], [0.8000053171239386], [0.7937744343702253], [0.7877302565685597]  …  [0.09365650307098096], [0.08466857141151082], [0.07537015885778554], [0.06574432300732702], [0.05577292502075988], [0.0454365265658191], [0.034714276457526935], [0.023583785847937345], [0.012020990683793992], [0.0]], 4.166532068929329, true, 103)

    SO (FB sweep): cost = 4.166532

### Direct (JuMP NLP)

``` julia
so_m = Model(Ipopt.Optimizer); set_silent(so_m)
set_optimizer_attribute(so_m, "tol", 1e-8)
@variable(so_m, 0<=sS[1:N+1]<=1); @variable(so_m, 0<=sI[1:N+1]<=1)
@variable(so_m, 0<=sR[1:N+1]<=1); @variable(so_m, 0<=sU[1:N+1]<=1)
@constraint(so_m, sS[1]==0.99); @constraint(so_m, sI[1]==0.01); @constraint(so_m, sR[1]==0.0)
@constraint(so_m, [t=1:N], sS[t+1]==sS[t]-β_v*(1-sU[t])*sS[t]*sI[t]*Δt)
@constraint(so_m, [t=1:N], sI[t+1]==sI[t]+(β_v*(1-sU[t])*sS[t]*sI[t]-γ_v*sI[t])*Δt)
@constraint(so_m, [t=1:N], sR[t+1]==sR[t]+γ_v*sI[t]*Δt)
@objective(so_m, Min, sum((c_I_v*sI[t]+0.5*c_u_v*sU[t]^2)*Δt for t in 1:N))
optimize!(so_m)
```

    ******************************************************************************
    This program contains Ipopt, a library for large-scale nonlinear optimization.
     Ipopt is released as open source code under the Eclipse Public License (EPL).
             For more information visit https://github.com/coin-or/Ipopt
    ******************************************************************************

    SO (JuMP):     cost = 4.166532

## Nash Equilibrium

### Indirect

``` julia
nash_fb = solve_nash_mfg(
    acset_to_mfg_problem(game, init; T=T, Δt=Δt, type=:nash, player=:individual);
    maxiter=300, tol=1e-6)
```

    MFGSolution([[0.99, 0.01, 0.0], [0.9891375850268259, 0.01036241497317405, 0.0005], [0.9882496130940243, 0.01073226615731695, 0.0010181207486587027], [0.9873359806472101, 0.011109285296265287, 0.0015547340565245501], [0.9863966293631089, 0.011493172315553142, 0.0021101983213378146], [0.985431547737629, 0.01188359532525544, 0.002684856937115472], [0.984440772436194, 0.012280190860427701, 0.0032790367033782436], [0.9834243893825766, 0.012682564371023714, 0.003893046246399629], [0.982382534564585, 0.013090290970464094, 0.004527174464950814], [0.9813153945375737, 0.013502916448952214, 0.0051816890134740185]  …  [0.6947065842464036, 0.02162807338950777, 0.2836653423640884], [0.693416626650823, 0.021836627315613005, 0.2847467460335638], [0.6920963831845124, 0.02206503941614303, 0.2858385773993445], [0.690742928578455, 0.022315242051393243, 0.2869418293701516], [0.6893529828264453, 0.02258942570083325, 0.28805759147272125], [0.6879228538407828, 0.022890083401454146, 0.2891870627577629], [0.6864483684251328, 0.023220064647031427, 0.2903315669278356], [0.6849247886689861, 0.02358264117082653, 0.2914925701601872], [0.6833467100151638, 0.023981587766107572, 0.2926717022187285], [0.6817079361050729, 0.024421282287893146, 0.2938707816070339]], [[7.124588121013242, 19.99992546693656, 0.0], [7.112531154690706, 19.99992164554468, 0.0], [7.100057217015846, 19.999917628225848, 0.0], [7.087159169479974, 19.999913404934677, 0.0], [7.073830260634838, 19.999908965110738, 0.0], [7.060064158520191, 19.999904297652158, 0.0], [7.045854982110873, 19.999899390887858, 0.0], [7.031197331488537, 19.99989423254837, 0.0], [7.016086316442391, 19.999888809735168, 0.0], [7.0005175832070305, 19.999883108888383, 0.0]  …  [0.06578061046928738, 7.247436967564525, 0.0], [0.05263443043066015, 6.593599079287218, 0.0], [0.04064624096315986, 5.906238205625726, 0.0], [0.029921126505182142, 5.183635586365654, 0.0], [0.0205775994974933, 4.423984338571902, 0.0], [0.0127498523051458, 3.6253849384403503, 0.0], [0.006590483717795789, 2.7858404714988505, 0.0], [0.0022738215698445284, 1.903251639280803, 0.0], [0.0, 0.975411509985733, 0.0], [0.0, 0.0, 0.0]], [[0.12887376447065588], [0.13367358962761594], [0.1385830219022378], [0.14359942643671728], [0.1487197663254997], [0.15394059851087577], [0.1592580724112588], [0.16466793146336914], [0.1701655177316373], [0.17574577970537156]  …  [0.15395809835521637], [0.14146859845537443], [0.12808486989718224], [0.11371702435690581], [0.0982631846301079], [0.08160743322438692], [0.0636173275626734], [0.04414087180399712], [0.02300280238092639], [0.0]], 7.54760770050344, true, 40)

    Nash (FB sweep): cost = 7.547608

### Direct (FBODE feasibility)

The Nash equilibrium is encoded as a feasibility problem: forward SIR
dynamics, backward $J_S$ equation, and the FOC
$c_u \cdot u = \beta \cdot I \cdot (J_I - J_S)$ are all constraints with
`Min 0` as objective.

``` julia
n_m = Model(Ipopt.Optimizer); set_silent(n_m)
@variable(n_m, 0<=nS[1:N+1]<=1); @variable(n_m, 0<=nI[1:N+1]<=1)
@variable(n_m, 0<=nR[1:N+1]<=1); @variable(n_m, 0<=nU[1:N+1]<=1)
@variable(n_m, nJS[1:N+1])
@constraint(n_m, nS[1]==0.99); @constraint(n_m, nI[1]==0.01); @constraint(n_m, nR[1]==0.0)
@constraint(n_m, nJS[N+1]==0.0); @constraint(n_m, nU[N+1]==0.0)
@constraint(n_m, [t=1:N], nS[t+1]==nS[t]-β_v*(1-nU[t])*nS[t]*nI[t]*Δt)
@constraint(n_m, [t=1:N], nI[t+1]==nI[t]+(β_v*(1-nU[t])*nS[t]*nI[t]-γ_v*nI[t])*Δt)
@constraint(n_m, [t=1:N], nR[t+1]==nR[t]+γ_v*nI[t]*Δt)
@constraint(n_m, [t=1:N], nJS[t]==nJS[t+1]+(0.5*c_u_v*nU[t]^2+β_v*(1-nU[t])*nI[t]*(JI[t+1]-nJS[t+1]))*Δt)
@constraint(n_m, [t=1:N], c_u_v*nU[t]==β_v*nI[t]*(JI[t+1]-nJS[t+1]))
@objective(n_m, Min, 0.0)
set_start_value.(nS, value.(sS)); set_start_value.(nI, value.(sI))
set_start_value.(nR, value.(sR)); set_start_value.(nU, value.(sU))
optimize!(n_m)
cost_nash_j = sum((c_I_v*value(nI[t])+0.5*c_u_v*value(nU[t])^2)*Δt for t in 1:N)
```

    7.547607277466876

    Nash (JuMP):     cost = 7.547607

## Stackelberg MPEC (JuMP only)

The Stackelberg is naturally a single NLP: the leader minimizes their
cost subject to follower dynamics, backward $J_S$, and follower FOC
(which now includes $(1-\lambda)$). JuMP handles this bilevel problem
efficiently as an MPEC. We use this section as the **direct benchmark**
for the leadership scenario, while the strict indirect/direct equality
checks below are for Nash and Social Optimum.

``` julia
c_inf=5.0; c_lam=0.5; λ_max=0.5
st = Model(Ipopt.Optimizer); set_silent(st)
@variable(st, 0<=tS[1:N+1]<=1); @variable(st, 0<=tI[1:N+1]<=1)
@variable(st, 0<=tR[1:N+1]<=1); @variable(st, 0<=tU[1:N+1]<=1)
@variable(st, 0<=tL[1:N+1]<=λ_max); @variable(st, tJS[1:N+1])
@constraint(st, tS[1]==0.99); @constraint(st, tI[1]==0.01); @constraint(st, tR[1]==0.0)
@constraint(st, tJS[N+1]==0.0); @constraint(st, tU[N+1]==0.0)
@constraint(st, [t=1:N], tS[t+1]==tS[t]-β_v*(1-tL[t])*(1-tU[t])*tS[t]*tI[t]*Δt)
@constraint(st, [t=1:N], tI[t+1]==tI[t]+(β_v*(1-tL[t])*(1-tU[t])*tS[t]*tI[t]-γ_v*tI[t])*Δt)
@constraint(st, [t=1:N], tR[t+1]==tR[t]+γ_v*tI[t]*Δt)
@constraint(st, [t=1:N], tJS[t]==tJS[t+1]+(0.5*c_u_v*tU[t]^2+β_v*(1-tL[t])*(1-tU[t])*tI[t]*(JI[t+1]-tJS[t+1]))*Δt)
@constraint(st, [t=1:N], c_u_v*tU[t]==β_v*(1-tL[t])*tI[t]*(JI[t+1]-tJS[t+1]))
@objective(st, Min, sum((0.5*c_inf*tI[t]^2+0.5*c_lam*tL[t]^2)*Δt for t in 1:N))
set_start_value.(tS, value.(nS)); set_start_value.(tI, value.(nI))
set_start_value.(tR, value.(nR)); set_start_value.(tU, value.(nU))
set_start_value.(tJS, value.(nJS)); set_start_value.(tL, fill(0.0, N+1))
optimize!(st)
cost_stack_j = sum((c_I_v*value(tI[t])+0.5*c_u_v*value(tU[t])^2+0.5*c_lam*value(tL[t])^2)*Δt for t in 1:N)
```

    7.512585883403074

    Stackelberg (JuMP): cost = 7.512586

## Cross-Validation

``` julia
cost_so_j = objective_value(so_m)
err_so = abs(so_fb.cost - cost_so_j) / cost_so_j
err_nash = abs(nash_fb.cost - cost_nash_j) / cost_nash_j

println("=" ^ 65)
@printf("%-15s  %12s  %12s  %12s\n", "Game", "FB sweep", "JuMP", "Rel. error")
println("-" ^ 65)
@printf("%-15s  %12.6f  %12.6f  %12.2e\n", "Social Optimum", so_fb.cost, cost_so_j, err_so)
@printf("%-15s  %12.6f  %12.6f  %12.2e\n", "Nash MFG", nash_fb.cost, cost_nash_j, err_nash)
@printf("%-15s  %12s  %12.6f  %12s\n", "Stackelberg", "—*", cost_stack_j, "—")
println("=" ^ 65)
println("* Stackelberg is shown here as the direct benchmark from the same schema.\n")

PoA = cost_nash_j / cost_so_j
println("Welfare: SO($(round(cost_so_j,digits=4))) ≤ Stack($(round(cost_stack_j,digits=4))) ≤ Nash($(round(cost_nash_j,digits=4))), PoA=$(round(PoA,digits=4))")

if err_so < 1e-4 && err_nash < 1e-4
    println("\n✓ Both methods agree (< 1e-4 relative error) — FB sweep validated for Nash and Social Optimum.")
else
    error("Cross-validation exceeded 1e-4 tolerance: err_so=$err_so, err_nash=$err_nash")
end
```

    =================================================================
    Game                 FB sweep          JuMP    Rel. error
    -----------------------------------------------------------------
    Social Optimum       4.166532      4.166532      5.45e-10
    Nash MFG             7.547608      7.547607      5.60e-08
    Stackelberg                —*      7.512586             —
    =================================================================
    * Stackelberg is shown here as the direct benchmark from the same schema.

    Welfare: SO(4.1665) ≤ Stack(7.5126) ≤ Nash(7.5476), PoA=1.8115

    ✓ Both methods agree (< 1e-4 relative error) — FB sweep validated for Nash and Social Optimum.

## Pointwise Error

``` julia
I_so_fb = [m[2] for m in so_fb.m_traj]
I_nash_fb = [m[2] for m in nash_fb.m_traj]
u_so_fb = [u[1] for u in so_fb.u_traj]
u_nash_fb = [u[1] for u in nash_fb.u_traj]
I_so_jump = value.(sI)
I_nash_jump = value.(nI)
u_so_jump = value.(sU[1:N])
u_nash_jump = value.(nU[1:N])
ts_ctrl = ts[1:N]

err_I_so = max.(abs.(I_so_fb .- I_so_jump), 1e-12)
err_I_nash = max.(abs.(I_nash_fb .- I_nash_jump), 1e-12)
err_u_so = max.(abs.(u_so_fb .- u_so_jump), 1e-12)
err_u_nash = max.(abs.(u_nash_fb .- u_nash_jump), 1e-12)
```

    250-element Vector{Float64}:
     1.451868314739091e-7
     1.201199807676634e-7
     9.496928787822156e-8
     7.000080268215747e-8
     4.54952256978558e-8
     2.174405649979505e-8
     9.549042945256048e-10
     2.230265583325064e-8
     4.200463035730628e-8
     5.977676487134431e-8
     ⋮
     1.6633054267245484e-7
     1.5072836492824315e-7
     1.3372996465754738e-7
     1.1528119679693472e-7
     9.532975399351162e-8
     7.383142924810571e-8
     5.076045242469185e-8
     2.6126210528332194e-8
     1.0e-12

``` julia
p_err1 = plot(ts, err_I_so, label="SO |ΔI|", lw=2, color=:green, yscale=:log10)
plot!(p_err1, ts, err_I_nash, label="Nash |ΔI|", lw=2, color=:red, ls=:dot)
xlabel!(p_err1, "Time (days)")
ylabel!(p_err1, "Absolute error")
title!(p_err1, "State error: FB sweep vs JuMP")

p_err2 = plot(ts_ctrl, err_u_so, label="SO |Δu|", lw=2, color=:green, yscale=:log10)
plot!(p_err2, ts_ctrl, err_u_nash, label="Nash |Δu|", lw=2, color=:red, ls=:dot)
xlabel!(p_err2, "Time (days)")
ylabel!(p_err2, "Absolute error")
title!(p_err2, "Control error: FB sweep vs JuMP")

plot(p_err1, p_err2, layout=(1, 2), size=(800, 320))
```

![](06_validation_files/figure-commonmark/cell-17-output-1.svg)

    =================================================================
    Game                 max |ΔI|     mean |ΔI|      max |Δu|     mean |Δu|
    -----------------------------------------------------------------
    Social Optimum       2.76e-07      6.66e-09      2.14e-04      1.49e-06
    Nash MFG             1.63e-08      6.42e-09      4.78e-07      1.95e-07
    =================================================================

The direct NLP and the indirect forward-backward sweep solve the same
discretized optimality system: the KKT conditions of the JuMP problem
are the Euler-discretized Pontryagin equations. The error plots above
confirm that the automatically generated costates and FOCs line up with
the direct solver.

## Trajectory Overlay

``` julia
p1 = plot(ts, value.(nI), label="Nash", lw=2, color=:red, ls=:dot)
plot!(p1, ts, value.(tI), label="Stackelberg", lw=2, color=:blue)
plot!(p1, ts, value.(sI), label="Social Optimum", lw=2, color=:green, ls=:dash)
xlabel!(p1, "Time (days)"); ylabel!(p1, "Infected"); title!(p1, "Three games, one schema")

p2 = plot(ts, value.(nU), label="Nash u", lw=2, color=:red, ls=:dot)
plot!(p2, ts, value.(tU), label="Stack u", lw=2, color=:blue)
plot!(p2, ts, value.(sU), label="SO u", lw=2, color=:green, ls=:dash)
plot!(p2, ts, value.(tL), label="Stack λ", lw=2, color=:purple)
xlabel!(p2, "Time (days)"); ylabel!(p2, "Control"); title!(p2, "Controls")

plot(p1, p2, layout=(2,1), size=(700,500))
```

![](06_validation_files/figure-commonmark/cell-19-output-1.svg)
