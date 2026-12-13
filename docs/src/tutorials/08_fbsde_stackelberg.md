# Stochastic FBSDE Stackelberg Solver for Epidemic Games
Simon Frost

## Introduction

The deterministic Stackelberg solver in vignette 04 uses a
forward-backward ODE sweep with gradient descent over a
piecewise-constant leader basis. This works well for smooth,
moderate-dimensional problems but cannot reproduce the *stochastic
event-driven* formulation used in recent Stackelberg mean field game
(MFG) literature.

This vignette demonstrates the **FBSDE Stackelberg solver**, a
source-faithful Julia port of the TensorFlow-based solver from [Carmona,
Laurière & Tan (2023)](https://doi.org/10.1007/s13235-021-00421-z). Key
features:

- **Stochastic particle simulation**: discrete-state jump processes
  represent individual agents, with transitions governed by exponential
  clocks.
- **Neural network parameterisation**: the follower value function
  $Y_0$, the martingale increment process $Z(x,t)$, and the leader
  policy $\Lambda(t)$ are each represented by neural networks (Lux.jl).
- **BSDE formulation**: the backward stochastic differential equation
  couples $Y$, $Z$, and $\Lambda$ to the forward particle dynamics via
  the martingale representation $dY = -f \, dt + Z \, dM$, where
  $dM = dX - X Q \, dt$ is the compensated jump martingale.
- **Enzyme-based autodiff**: training uses `AutoEnzyme()` for gradient
  computation, which handles the discrete state mutations that defeat
  Zygote.

We demonstrate both the **SIR** and **SEIRD** epidemic models.

``` julia
using Pkg; Pkg.activate(@__DIR__)
if !isfile(joinpath(@__DIR__, "Manifest.toml"))
    Pkg.develop(path=joinpath(@__DIR__, "../.."))
    Pkg.add(["Catlab", "Plots", "Lux", "Optimisers", "Enzyme", "Random", "Statistics"])
end
Pkg.instantiate()
```

``` julia
using AlgebraicGames
using Plots
using Statistics
```

## SIR Stackelberg model

### Model setup

In the SIR contact-factor model, the **leader** (regulator) chooses two
time-varying contact factors:

- $\lambda_1(t)$: target contact factor for susceptibles
- $\lambda_2(t)$: contact factor for infected individuals

The **followers** (susceptible individuals) respond by choosing their
own contact factor $a_S(t)$ to minimise their expected cost, which
penalises both infection and deviation from the leader’s target. The
first-order condition gives:

$$\hat{a}_S = \lambda_1 + \frac{\beta \cdot I \cdot \lambda_2 \cdot (Z_S - Z_I)}{c_\lambda}$$

where $Z_S, Z_I$ are the follower’s martingale sensitivities in the
susceptible and infected states.

### Default parameters

The calibration matches the source code exactly:

``` julia
println("SIR Parameters:")
println("  β = 0.25  (transmission rate)")
println("  γ = 0.1   (recovery rate)")
println("  κ = 0.0   (waning immunity)")
println("  c_I = 0.5 (infection cost)")
println("  c_λ = 10  (control cost)")
println("  T = 30    (time horizon)")
println("  m₀ = [0.9, 0.1, 0.0]  (S, I, R)")
```

    SIR Parameters:
      β = 0.25  (transmission rate)
      γ = 0.1   (recovery rate)
      κ = 0.0   (waning immunity)
      c_I = 0.5 (infection cost)
      c_λ = 10  (control cost)
      T = 30    (time horizon)
      m₀ = [0.9, 0.1, 0.0]  (S, I, R)

### Training

We run the solver with a small training budget for illustration. The
FBSDE solver trains three neural networks simultaneously by minimising a
loss that combines the regulator’s running cost, regularisation
penalties, and the negative mean follower value:

$$\mathcal{L} = \text{reg\_cost} - \mathbb{E}[Y_T]$$

``` julia
sir_sol = sir_fbsde_stackelberg(
    n_maxstep=30,
    batch_size=40,
    valid_size=80,
    seed=42,
    verbose=true,
    lr_values=[1e-4, 1e-6, 1e-6],
    lr_boundaries=[15, 25]
)
```

    step:     0, loss: 2.5898e+00
    step:     1, loss: 2.2335e+00
    step:     5, loss: 2.5289e+00
    step:    10, loss: 1.0187e+00
    step:    15, loss: 1.5769e+00
    step:    20, loss: 2.2989e+00
    step:    25, loss: 1.9899e+00
    step:    30, loss: 1.5904e+00

    FBSDESolution(Dict("state_1" => [0.9, 0.9, 0.8875, 0.8875, 0.875, 0.875, 0.875, 0.875, 0.875, 0.8625  …  0.825, 0.8125, 0.8125, 0.8, 0.8, 0.7875, 0.7875, 0.7875, 0.7875, 0.7875], "state_3" => [0.0, 0.0125, 0.0125, 0.025, 0.025, 0.0375, 0.05, 0.0625, 0.075, 0.075  …  0.125, 0.125, 0.1375, 0.1375, 0.15, 0.15, 0.1625, 0.175, 0.1875, 0.2], "state_2" => [0.1, 0.0875, 0.1, 0.0875, 0.1, 0.0875, 0.075, 0.0625, 0.05, 0.0625  …  0.05, 0.0625, 0.05, 0.0625, 0.05, 0.0625, 0.05, 0.0375, 0.025, 0.0125]), [0.0, 2.0234031994683854, 2.11467771895198, 4.735786601886126, 5.83735030866784, 7.596619815143381, 7.745361911936781, 8.712110747285411, 9.448815772024506, 9.594131402629625  …  15.24989883684914, 15.52379338786993, 15.617982132119934, 18.19109843078063, 18.66564248582754, 19.088614116731925, 20.112014178874098, 21.0707067279223, 21.08473260971753, 26.170956096832494], [[0.4388255178928375, 0.6928946375846863], [0.43633216619491577, 0.6926030516624451], [0.4362345337867737, 0.6925754547119141], [0.4342452585697174, 0.6912422180175781], [0.43379583954811096, 0.690514862537384], [0.4334011375904083, 0.6893712282180786], [0.43338268995285034, 0.6892793774604797], [0.4333091676235199, 0.6887075304985046], [0.43330147862434387, 0.6883034706115723], [0.4333043098449707, 0.6882271766662598]  …  [0.4341222047805786, 0.6860225200653076], [0.4341822862625122, 0.6859469413757324], [0.43420320749282837, 0.6859214305877686], [0.434796541929245, 0.6853151321411133], [0.434908002614975, 0.6852198243141174], [0.4350070655345917, 0.6851386427879333], [0.4352448880672455, 0.6849556565284729], [0.4354635775089264, 0.68479984998703], [0.4354667067527771, 0.6847978234291077], [0.4365139603614807, 0.6841648817062378]], [0.44043781777401264, 0.4378060562174598, 0.43792213375015476, 0.43576512065276346, 0.4355354781191845, 0.4349205061917045, 0.43468467322813087, 0.43439222883427864, 0.4341667275536325, 0.43438557960129  …  0.43498037817688984, 0.43525472869536497, 0.43506108793170145, 0.4358668092895259, 0.4357639708171394, 0.4360767694923162, 0.4361002038466628, 0.43610479046269607, 0.43589417954021936, 0.43672736844221954], [2.5898227538948784, 2.2334895202649694, 2.5288515657677664, 1.018698327816969, 1.576949227433457, 2.2989261855975665, 1.9898940745550737, 1.590395973831406], 1.7222511966034486)

### Loss curve

The loss should decrease during training, reflecting the networks
learning to coordinate leader and follower strategies:

``` julia
plot(sir_sol.loss_history, xlabel="Evaluation step", ylabel="Loss",
     title="SIR FBSDE Training Loss", lw=2, legend=false)
```

![](08_fbsde_stackelberg_files/figure-commonmark/cell-6-output-1.svg)

### Epidemic trajectory

The trained model produces population proportions over time. The
susceptible proportion decreases as agents become infected or recover:

``` julia
t = sir_sol.t_path
S = sir_sol.prop_paths["state_1"]
I = sir_sol.prop_paths["state_2"]
R = sir_sol.prop_paths["state_3"]

p_sir = plot(t, S, label="S", lw=2, xlabel="Time", ylabel="Proportion",
             title="SIR FBSDE: Population Trajectories")
plot!(p_sir, t, I, label="I", lw=2)
plot!(p_sir, t, R, label="R", lw=2)
p_sir
```

![](08_fbsde_stackelberg_files/figure-commonmark/cell-7-output-1.svg)

### Leader policy (Λ)

The leader’s contact factors $\lambda_1(t)$ and $\lambda_2(t)$ evolve
over time. Lower values indicate stricter regulation:

``` julia
λ1 = [l[1] for l in sir_sol.lambda_path]
λ2 = [l[2] for l in sir_sol.lambda_path]

p_lam = plot(t, λ1, label="λ₁ (susceptible target)", lw=2,
             xlabel="Time", ylabel="Contact factor",
             title="SIR FBSDE: Leader Policy", ylim=(0, 1.1))
plot!(p_lam, t, λ2, label="λ₂ (infected factor)", lw=2, ls=:dash)
p_lam
```

![](08_fbsde_stackelberg_files/figure-commonmark/cell-8-output-1.svg)

### Follower response (â_S)

The follower’s optimal contact factor responds to both the leader’s
policy and the epidemic state:

``` julia
plot(t, sir_sol.a_hat_S_path, label="â_S (follower contact factor)", lw=2,
     xlabel="Time", ylabel="Contact factor",
     title="SIR FBSDE: Follower Response", ylim=(0, 1.5))
```

![](08_fbsde_stackelberg_files/figure-commonmark/cell-9-output-1.svg)

## SEIRD Stackelberg model

The SEIRD model extends SIR with **Exposed** (latent) and **Dead**
compartments. The state order is (S, E, I, R, D). The leader now has
three policy dimensions, though only two actively enter the dynamics
(the exposed-control dimension appears only in the regularisation
penalty — a quirk faithfully reproduced from the source).

Key differences from SIR:

- **Branching transitions**: infected individuals either recover (at
  rate $\gamma$) or die (at rate $\delta$), each drawn stochastically
  per particle.
- **Death penalty**: the terminal cost includes a penalty proportional
  to the final death proportion.
- **Follower FOC**: uses $Z_S - Z_I$ rather than $Z_S - Z_E$ (a
  source-faithful quirk).

### Training

``` julia
seird_sol = seird_fbsde_stackelberg(
    n_maxstep=30,
    batch_size=40,
    valid_size=80,
    seed=42,
    verbose=true,
    lr_values=[1e-3, 1e-4, 1e-5],
    lr_boundaries=[15, 25]
)
```

    step:     0, loss: 6.6061e+00
    step:     1, loss: 7.1946e+00
    step:     5, loss: 3.8823e+00
    step:    10, loss: 6.4225e+00
    step:    15, loss: 2.0425e+00
    step:    20, loss: 1.9172e+00
    step:    25, loss: 4.8779e+00
    step:    30, loss: 4.9361e+00

    FBSDESolution(Dict("state_4" => [0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0  …  0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0], "state_5" => [0.0, 0.0125, 0.0125, 0.0125, 0.0125, 0.0125, 0.0125, 0.0125, 0.0125, 0.0125  …  0.325, 0.325, 0.3375, 0.35, 0.3625, 0.3625, 0.35, 0.35, 0.3625, 0.375], "state_1" => [0.9, 0.9, 0.8875, 0.8875, 0.875, 0.875, 0.8625, 0.8625, 0.85, 0.85  …  0.5125, 0.5125, 0.5125, 0.5125, 0.5125, 0.5, 0.5125, 0.5125, 0.5125, 0.5125], "state_3" => [0.1, 0.0875, 0.0875, 0.1, 0.1, 0.1125, 0.1125, 0.125, 0.125, 0.1375  …  0.15, 0.1625, 0.15, 0.1375, 0.125, 0.125, 0.125, 0.1375, 0.125, 0.1125], "state_2" => [0.0, 0.0, 0.0125, 0.0, 0.0125, 0.0, 0.0125, 0.0, 0.0125, 0.0  …  0.0125, 0.0, 0.0, 0.0, 0.0, 0.0125, 0.0125, 0.0, 0.0, 0.0]), [0.0, 0.46587621568136717, 0.847888724617138, 1.1707336745734593, 3.089319829050577, 3.4064634340572995, 3.978418784682459, 4.024478470823065, 5.148312510171326, 5.9621633009563215  …  26.76155535886649, 26.808720348084655, 26.940137618303268, 27.152618818706383, 27.357927279296053, 28.311910925712464, 28.79570003272549, 29.039580803651724, 29.57693728926999, 29.760769958657853], [[0.6606265902519226, 0.537287175655365, 0.7436238527297974], [0.659647524356842, 0.5376455783843994, 0.7446428537368774], [0.6588932275772095, 0.5379400253295898, 0.7452953457832336], [0.6583113670349121, 0.5381916761398315, 0.7457042932510376], [0.6561271548271179, 0.5395602583885193, 0.7458052039146423], [0.6559354066848755, 0.53972327709198, 0.7455646991729736], [0.6556560397148132, 0.5399511456489563, 0.7450493574142456], [0.6556363701820374, 0.5399657487869263, 0.7450047731399536], [0.6552280187606812, 0.5401620864868164, 0.7438725829124451], [0.6549705266952515, 0.5401471853256226, 0.7430832982063293]  …  [0.6524522304534912, 0.5384384989738464, 0.7388869524002075], [0.6524518132209778, 0.5384383201599121, 0.7388867139816284], [0.6524507999420166, 0.5384377837181091, 0.7388859391212463], [0.6524491310119629, 0.5384368896484375, 0.738884687423706], [0.6524477601051331, 0.5384361743927002, 0.7388835549354553], [0.6524416208267212, 0.5384329557418823, 0.7388790249824524], [0.6524391174316406, 0.5384315848350525, 0.7388771176338196], [0.6524378657341003, 0.5384310483932495, 0.7388761639595032], [0.6524354815483093, 0.5384297966957092, 0.7388743758201599], [0.652434766292572, 0.5384294390678406, 0.7388738393783569]], [0.6577968420618984, 0.6571675871640255, 0.6564114345242841, 0.655474255857991, 0.6532985848671378, 0.6527561036788931, 0.6524820062815281, 0.6521101371813047, 0.6517126525273617, 0.6511110218264631  …  0.6482701889903066, 0.6479212533040569, 0.6482687080615923, 0.648615493937268, 0.6489625868833306, 0.6489562256474102, 0.6489536071103762, 0.6486037409015104, 0.6489497857042188, 0.6492975992060688], [6.606117842698035, 7.194631576940927, 3.8822763051524687, 6.422482640879087, 2.0425339147928163, 1.9171917300220058, 4.877922829818122, 4.936097391010943], 4.418995570001429)

### Loss curve

``` julia
plot(seird_sol.loss_history, xlabel="Evaluation step", ylabel="Loss",
     title="SEIRD FBSDE Training Loss", lw=2, legend=false)
```

![](08_fbsde_stackelberg_files/figure-commonmark/cell-11-output-1.svg)

### Epidemic trajectory

``` julia
t_seird = seird_sol.t_path
S_seird = seird_sol.prop_paths["state_1"]
E_seird = seird_sol.prop_paths["state_2"]
I_seird = seird_sol.prop_paths["state_3"]
R_seird = seird_sol.prop_paths["state_4"]
D_seird = seird_sol.prop_paths["state_5"]

p_seird = plot(t_seird, S_seird, label="S", lw=2, xlabel="Time", ylabel="Proportion",
               title="SEIRD FBSDE: Population Trajectories")
plot!(p_seird, t_seird, E_seird, label="E", lw=2)
plot!(p_seird, t_seird, I_seird, label="I", lw=2)
plot!(p_seird, t_seird, R_seird, label="R", lw=2)
plot!(p_seird, t_seird, D_seird, label="D", lw=2, ls=:dash)
p_seird
```

![](08_fbsde_stackelberg_files/figure-commonmark/cell-12-output-1.svg)

### Leader policy

``` julia
λ1_seird = [l[1] for l in seird_sol.lambda_path]
λ2_seird = [l[2] for l in seird_sol.lambda_path]
λ3_seird = [l[3] for l in seird_sol.lambda_path]

p_lam_seird = plot(t_seird, λ1_seird, label="λ₁ (susceptible)", lw=2,
                   xlabel="Time", ylabel="Contact factor",
                   title="SEIRD FBSDE: Leader Policy", ylim=(0, 1.1))
plot!(p_lam_seird, t_seird, λ2_seird, label="λ₂ (exposed, penalty only)", lw=2, ls=:dash)
plot!(p_lam_seird, t_seird, λ3_seird, label="λ₃ (infected)", lw=2, ls=:dot)
p_lam_seird
```

![](08_fbsde_stackelberg_files/figure-commonmark/cell-13-output-1.svg)

## Comparison: deterministic vs stochastic Stackelberg

The deterministic Stackelberg solver (from vignette 04) uses a different
algorithm: forward-backward ODE sweeps with gradient descent over a
piecewise-constant leader basis. The two approaches solve fundamentally
different mathematical objects:

| Aspect | Deterministic (ODE) | Stochastic (FBSDE) |
|----|----|----|
| **Forward dynamics** | ODE (continuous proportions) | Jump process (discrete particles) |
| **Backward dynamics** | Adjoint ODE | BSDE with martingale increments |
| **Leader parameterisation** | Piecewise-constant basis | Neural network $\Lambda(t)$ |
| **Follower response** | Analytic FOC + direct update | Neural network $Z(x,t) \to \hat{a}_S$ |
| **Training** | Finite-difference gradient descent | Stochastic gradient descent (Enzyme) |
| **Convergence** | Fast (10–50 iterations) | Slow (hundreds–thousands of steps) |

We can compare the epidemic outcomes. The deterministic solver is faster
for this problem size, while the FBSDE solver is more faithful to the
original stochastic formulation and scales better to complex models.

``` julia
det_stack = sir_contact_stackelberg(; T=30.0, Δt=0.1, S0=0.9, I0=0.1)
det_sol = solve_stackelberg_mfg(det_stack; n_basis=10, maxiter=20, lr=0.01)

# Compare final infected fractions
det_finalI = det_sol.follower.m_traj[end][2]
fbsde_finalI = sir_sol.prop_paths["state_2"][end]

println("Final infected fraction:")
println("  Deterministic Stackelberg: $(round(det_finalI, digits=4))")
println("  FBSDE Stackelberg:         $(round(fbsde_finalI, digits=4))")
```

    Final infected fraction:
      Deterministic Stackelberg: 0.0061
      FBSDE Stackelberg:         0.0125

``` julia
ts_det = range(0, 30, length=length(det_sol.follower.m_traj))

p_compare = plot(ts_det, [m[2] for m in det_sol.follower.m_traj],
                 label="Deterministic", lw=2,
                 xlabel="Time", ylabel="Infected (I)",
                 title="SIR Stackelberg: Deterministic vs FBSDE")
plot!(p_compare, sir_sol.t_path, sir_sol.prop_paths["state_2"],
      label="FBSDE", lw=2, ls=:dash)
p_compare
```

![](08_fbsde_stackelberg_files/figure-commonmark/cell-15-output-1.svg)

## Algorithm details

### Neural network architecture

Each model uses three subnetworks, all with sigmoid hidden activations
and 100 hidden units:

**SIR (6 layers per network):**

- $Y_0$: $\mathbb{R}^{N_s+1} \to \mathbb{R}^1$ — initial follower value
  (output: ReLU then negated)
- $Z$: $\mathbb{R}^{N_s+1} \to \mathbb{R}^{N_s}$ — martingale
  sensitivities (no output activation)
- $\Lambda$: $\mathbb{R}^1 \to \mathbb{R}^{N_\lambda}$ — leader contact
  factors (output: sigmoid ∈ \[0,1\])

**SEIRD (5 layers per network):** Same structure with adjusted
dimensions ($N_s = 5$, $N_\lambda = 3$).

### Weight initialisation

Hidden layers use `RandomNormal(0, 0.5)` for weights and zero biases,
matching the source TensorFlow code. Output layers use Glorot uniform
initialisation.

### Training loop

1.  Sample $n_{\text{batch}}$ initial particle configurations
2.  Forward simulate the jump process using $Q$-matrix transition rates
3.  At each step, compute martingale increments
    $\Delta M = \Delta X - X Q \Delta t$
4.  Update $Y \leftarrow Y - f \, \Delta t + Z \cdot \Delta M$ (BSDE
    dynamics)
5.  Accumulate regulator running cost + terminal penalty
6.  Loss = regulator cost $- \mathbb{E}[Y_T]$
7.  Backpropagate through Enzyme; update via Adam

### Learning rate schedule

A piecewise-constant schedule reduces the learning rate at specified
step boundaries. For SIR: $[10^{-4}, 10^{-6}, 10^{-6}]$ at boundaries
$[100, 200]$. For SEIRD: $[10^{-3}, 10^{-4}, 10^{-5}]$.

## Summary

The FBSDE Stackelberg solver provides a source-faithful implementation
of the stochastic particle-based formulation from the research
literature. It complements the deterministic ODE Stackelberg solver:

- **Use the deterministic solver** (vignette 04) for fast exploration,
  parameter sweeps, and problems where the ODE approximation is
  adequate.
- **Use the FBSDE solver** for problems where the stochastic dynamics
  are essential, for comparison with the reference implementation, or
  when the neural network parameterisation offers advantages (e.g.,
  high-dimensional leader policies).

Both solvers are accessible through the same `AlgebraicGames.jl`
interface, with convenience constructors `sir_contact_stackelberg` /
`sir_fbsde_stackelberg` and `seird_contact_stackelberg` /
`seird_fbsde_stackelberg`.
