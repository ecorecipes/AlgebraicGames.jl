# Validation: Forward-Backward Sweep vs JuMP for All Game Types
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
vignette validates agreement for Nash and Social Optimum, and shows the
Stackelberg MPEC via JuMP.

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
T=100.0; N=1000; Δt=T/N; ts=collect(range(0.0,T,length=N+1))
JI = [(c_I_v/γ_v)*(1-exp(-γ_v*(T-ts[t]))) for t in 1:N+1];
```

## Social Optimum

### Indirect (FB sweep from schema)

``` julia
so_fb = solve_social_optimum(
    acset_to_mfg_problem(game, init; T=T, Δt=Δt, type=:social_optimum);
    maxiter=1000, tol=1e-5, damping=0.1)
```

    MFGSolution([[0.99, 0.01, 0.0], [0.9898934188376015, 0.009856581162398508, 0.00025], [0.9897873362530133, 0.009716249217926784, 0.0004964145290599626], [0.9896817627276673, 0.009578916512824574, 0.0007393207595081323], [0.9895767078367503, 0.009444498490920857, 0.0009787936723287466], [0.9894721803032683, 0.009312913562129786, 0.001214906134601768], [0.989368188048921, 0.009184082977423806, 0.0014477289736550126], [0.9892647382383442, 0.009057930713565048, 0.0016773310480906079], [0.989161837325516, 0.008934383358554034, 0.0019037793159297342], [0.9890594910957127, 0.008813370004393492, 0.002127138899893585]  …  [0.9354606905861368, 0.01036330731609998, 0.05417600209776344], [0.9349961263033965, 0.010568788915937792, 0.054435084780665936], [0.9345201881775055, 0.010780507318930375, 0.05469930450356438], [0.9340324714234797, 0.010998711389982976, 0.05496881718653764], [0.9335325527950628, 0.011223662233650275, 0.055243784971287214], [0.9330199895671722, 0.011455633905699479, 0.05552437652712847], [0.9324943184530899, 0.011694914172139302, 0.05581076737477096], [0.9319550544516617, 0.011941805319264014, 0.05610314022907444], [0.9314016896193907, 0.012196625018553339, 0.056401685362056045], [0.930833691761894, 0.012459707250586241, 0.05670660098751988]], [[11.722925655349993, 90.04672782625228, 0.0], [11.714392491779297, 90.97635346949059, 0.0], [11.705797257745852, 91.91090949272795, 0.0], [11.697141222527675, 92.85038502144363, 0.0], [11.688425619924113, 93.79476900522364, 0.0], [11.679651649564505, 94.74405022371081, 0.0], [11.670820478162572, 95.6982172929562, 0.0], [11.661933240409724, 96.65725863798576, 0.0], [11.652991040231774, 97.6211625091498, 0.0], [11.643994951845812, 98.5899169824013, 0.0]  …  [0.009939238402088721, 4.882659116599331, 0.0], [0.007808765532345844, 4.297793372719122, 0.0], [0.00591643112994977, 3.723469700472549, 0.0], [0.004269639136627914, 3.159708427706001, 0.0], [0.0028760958479431354, 2.6065291865274403, 0.0], [0.001743825193810151, 2.063950898764043, 0.0], [0.0008811849382411497, 1.531991760904163, 0.0], [0.00029688386238567606, 1.0106692284992396, 0.0], [0.0, 0.5, 0.0], [0.0, 0.0, 0.0]], [[0.7846845204070568], [0.7825500317116106], [0.7804444191528148], [0.7783670554964607], [0.776317333063606], [0.7742946630730094], [0.7722984669919837], [0.770328186547808], [0.7683832791959258], [0.7664632175666685]  …  [0.04635123102583282], [0.041588772206646994], [0.036735719644633916], [0.031789509546346156], [0.02674748425856072], [0.02160688811206921], [0.016364863053425136], [0.0110184440527132], [0.005564554274702124], [0.0]], 7.383362615660765, true, 108)

    SO (FB sweep): cost = 7.383363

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

    SO (JuMP):     cost = 7.383363

## Nash Equilibrium

### Indirect

``` julia
nash_fb = solve_nash_mfg(
    acset_to_mfg_problem(game, init; T=T, Δt=Δt, type=:nash, player=:individual);
    maxiter=300, tol=1e-5)
```

    MFGSolution([[0.99, 0.01, 0.0], [0.9895494772634391, 0.010200522736560852, 0.00025], [0.9890910659841382, 0.010403920947447768, 0.0005050130684140213], [0.9886247000649021, 0.010610188842997673, 0.0007651110921002155], [0.9881503157145689, 0.010819318472255915, 0.0010303658131751573], [0.9876678515614826, 0.011031299663535776, 0.0013008487749815551], [0.9871772487668081, 0.01124611996662188, 0.0015766312665699495], [0.9866784511374367, 0.011463764596827762, 0.0018577842657354965], [0.9861714052382218, 0.011684216381121982, 0.0021443783806561903], [0.985656060503275, 0.01190745570654065, 0.00243648379018424]  …  [0.5137870694152594, 0.0063449285231986785, 0.47986800206154245], [0.5136278604544353, 0.006345514270942791, 0.4800266252746224], [0.5134682544534803, 0.006346482415124225, 0.480185263131396], [0.5133082309487533, 0.0063478438594731, 0.4803439251917741], [0.5131477687727819, 0.006349609938957656, 0.48050262128826093], [0.5129868460220747, 0.006351792441190935, 0.4806613615367349], [0.5128254400230996, 0.006354403629136229, 0.48082015634776465], [0.5126635272963032, 0.006357456265204246, 0.48097901643849306], [0.5125010835180347, 0.006360963636842587, 0.4811379528451232], [0.5123380834802297, 0.006364939583726555, 0.48129697693604423]], [[11.060711848154883, 20.04105866492177, 0.0], [11.056420953696934, 20.04190443653685, 0.0], [11.052045720952306, 20.042763257702095, 0.0], [11.047585008058851, 20.04363514737155, 0.0], [11.043037678354757, 20.04452011625609, 0.0], [11.038402601301717, 20.045418166541833, 0.0], [11.033678653427586, 20.046329291612, 0.0], [11.028864719287487, 20.04725347577312, 0.0], [11.023959692442228, 20.048190693986314, 0.0], [11.018962476452803, 20.049140911604603, 0.0]  …  [0.005342970168968473, 4.075332867659759, 0.0], [0.0041944627117042384, 3.666994220022516, 0.0], [0.0031754989663239546, 3.248188327843957, 0.0], [0.0022897880076318293, 2.818646503196323, 0.0], [0.001541178638707235, 2.3780931418843436, 0.0], [0.0009336659198943536, 1.9262455441116328, 0.0], [0.00047139807472099777, 1.462813730398309, 0.0], [0.0001586837988166439, 0.9875002526157703, 0.0], [0.0, 0.5, 0.0], [0.0, 0.0, 0.0]], [[0.08985305745282483], [0.09170829347585109], [0.09359252423872731], [0.09550581591922436], [0.09744821759361502], [0.09941976063776208], [0.10142045813516337], [0.10345030429364115], [0.10550927387241765], [0.10759732162137164]  …  [0.02582337099421623], [0.023240600513694684], [0.020591624178526946], [0.017874258073963253], [0.01508623092512153], [0.012225179756136585], [0.009288645286800219], [0.00627406704795295], [0.0031787781953452874], [0.0]], 11.632171712164714, true, 33)

    Nash (FB sweep): cost = 11.632172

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

    11.640350576857196

    Nash (JuMP):     cost = 11.640351

## Stackelberg MPEC (JuMP only)

The Stackelberg is naturally a single NLP: the leader minimizes their
cost subject to follower dynamics, backward $J_S$, and follower FOC
(which now includes $(1-\lambda)$). JuMP handles this bilevel problem
efficiently as an MPEC.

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

    11.572877585112476

    Stackelberg (JuMP): cost = 11.572878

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
println("* Stackelberg: JuMP MPEC is the natural solver.\n")

PoA = cost_nash_j / cost_so_j
println("Welfare: SO($(round(cost_so_j,digits=4))) ≤ Stack($(round(cost_stack_j,digits=4))) ≤ Nash($(round(cost_nash_j,digits=4))), PoA=$(round(PoA,digits=4))")

if err_so < 1e-4 && err_nash < 1e-4
    println("\n✓ Both methods agree — FB sweep validated for all game types.")
end
```

    =================================================================
    Game                 FB sweep          JuMP    Rel. error
    -----------------------------------------------------------------
    Social Optimum       7.383363      7.383363      2.00e-10
    Nash MFG            11.632172     11.640351      7.03e-04
    Stackelberg                —*     11.572878             —
    =================================================================
    * Stackelberg: JuMP MPEC is the natural solver.

    Welfare: SO(7.3834) ≤ Stack(11.5729) ≤ Nash(11.6404), PoA=1.5766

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

![](06_validation_files/figure-commonmark/cell-16-output-1.svg)
