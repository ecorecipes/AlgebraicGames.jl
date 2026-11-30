#=
StrategicVaccination: the multi-population epidemic mean field game of Liu &
Dayanıklı and collaborators. A single FBODE solver covers **two matched papers**:

  * Liu & Dayanıklı (2026), "Modeling Epidemic Spread with Strategic Vaccination
    and Socialization" (arXiv:2604.22946) — the *theory* paper: **linear**
    vaccination cost ⇒ an at-most-one-jump **bang-bang** vaccination rate, with
    absorbing R (no waning). Code: github.com/huaningliu/BangBangEpidemicMFG.

  * Liu, Yang, Larsen, Martinez & Dayanıklı (2025), "Incorporating Authority
    Perception, Economic Status, and Behavioral Response in Infectious Disease
    Control" (arXiv:2512.23188) — the *application* paper: **quadratic**
    vaccination cost ⇒ a smooth **interior** vaccination rate, **waning immunity**
    R→S, and two behavioral types (authority *follower* vs *indifferent*).
    Code: github.com/huaningliu/incorpMFGNumerical.

This is the *lowered* (executable) representation. The higher-level categorical
representation lives in `StrategicVaccinationGames.jl`.

## Model

Epidemic states E = {S, I, R}, K groups with proportions mᵏ. The representative
agent of group k chooses a per-state socialization level αᵏ(e) ∈ [0,1] and a
vaccination rate νᵏ ∈ [0,V]. Transition rates:

    S → I :  βᵏ · αᵏ(S) · Zᵏ        (transmission)
    S → R :  κᵏ · νᵏ                 (vaccination)
    I → R :  γᵏ                      (recovery)
    R → S :  ηᵏ                      (waning immunity; ηᵏ = 0 ⇒ R absorbing)

with infection pressure  Zᵏ = Σ_l w(k,l) · ᾱ^l(I) · p^l(I) · m^l,  where the
average infected socialization is ᾱ^l(I) = λ^{l,I} for followers and ξ^l_I for
indifferents.

Cost functional, by behavioral type — *follower*: cᵏ_λ(λ^{k,S}−α)² + vax in S,
(λ^{k,I}−α)² + cᵏ_I in I, (λ^{k,R}−α)² in R; *indifferent*: cᵏ_λ(1−α)² + vax in S,
(ξ_I−α)² + cᵏ_I in I, (1−α)² in R. The vaccination cost `vax` is `cᵏ_ν·ν`
(linear ⇒ bang-bang) or `cᵏ_ν·ν²` (quadratic ⇒ interior).

## Equilibrium controls

    α̂ᵏ(S) = τᵏ_S + βᵏ Zᵏ (uᵏ(S) − uᵏ(I)) / (2 cᵏ_λ)        clamped to [0,1]
    ν̂ᵏ    = 𝟙{ κᵏ(uᵏ(S)−uᵏ(R)) > cᵏ_ν } · V                 (linear cost)
          = clamp( κᵏ(uᵏ(S)−uᵏ(R)) / (2 cᵏ_ν), 0, V )        (quadratic cost)

where the socialization target τᵏ_S = λ^{k,S} (follower) or 1 (indifferent).

## Forward (KFP) / backward (HJB)

    ṗᵏ(S) = −βᵏ α̂ᵏ(S) Zᵏ pᵏ(S) − κᵏ ν̂ᵏ pᵏ(S) + ηᵏ pᵏ(R)
    ṗᵏ(I) =  βᵏ α̂ᵏ(S) Zᵏ pᵏ(S) − γᵏ pᵏ(I)
    ṗᵏ(R) =  γᵏ pᵏ(I) + κᵏ ν̂ᵏ pᵏ(S) − ηᵏ pᵏ(R)

    u̇ᵏ(S) =  βᵏ α̂ᵏ(S) Zᵏ (uᵏ(S)−uᵏ(I)) + κᵏ ν̂ᵏ (uᵏ(S)−uᵏ(R))
             − cᵏ_λ(τᵏ_S−α̂ᵏ(S))² − vax
    u̇ᵏ(I) =  γᵏ (uᵏ(I) − uᵏ(R)) − cᵏ_I
    u̇ᵏ(R) =  ηᵏ (uᵏ(R) − uᵏ(S))

with uᵏ_T(e) = 0 and pᵏ_0(e) = π^k_0(e). When ηᵏ ≡ 0 the value functions have the
closed forms uᵏ(R) = 0 and uᵏ(I) = (cᵏ_I/γᵏ)(1 − e^{−γᵏ(T−t)}) (used as a fast,
exact path); with waning all three are integrated jointly.
=#

# State-component indices
const _SV_S = 1
const _SV_I = 2
const _SV_R = 3

"""
    StrategicVaccinationMFG

Parameters of the strategic-vaccination/socialization MFG. Rate/cost parameters
are per-group vectors of length `K`. Extensions beyond the bang-bang baseline:
`η` (waning immunity R→S, default 0), `follower` (behavioral type, default all
`true`), `ξI` (indifferents' sickness-related socialization, default `λI`),
`vacc_cost` (`:linear` ⇒ bang-bang, default; `:quadratic` ⇒ interior), and `V`
(vaccination cap, default 1).
"""
struct StrategicVaccinationMFG
    K::Int
    m::Vector{Float64}
    β::Vector{Float64}
    κ::Vector{Float64}
    γ::Vector{Float64}
    c_ν::Vector{Float64}
    c_I::Vector{Float64}
    c_λ::Vector{Float64}
    λS::Vector{Float64}
    λI::Vector{Float64}
    λR::Vector{Float64}
    w::Matrix{Float64}
    π0::Matrix{Float64}
    η::Vector{Float64}
    follower::Vector{Bool}
    ξI::Vector{Float64}
    vacc_cost::Symbol
    V::Float64
end

_asvec(x, K) = x isa AbstractVector ? collect(float.(x)) : fill(float(x), K)
_asbool(x, K) = x isa AbstractVector ? collect(Bool.(x)) : fill(Bool(x), K)

"""
    StrategicVaccinationMFG(; K=1, m, β, κ, γ, c_ν, c_I, c_λ, λS, λI, λR, w, π0,
                            η=0, follower=true, ξI=nothing, vacc_cost=:linear, V=1.0)

Keyword constructor. Scalar arguments are broadcast to all `K` groups. `w`
defaults to the identity (no cross-group coupling); `π0` to `(0.99, 0.01, 0.0)`
per group; `ξI` defaults to `λI`.
"""
function StrategicVaccinationMFG(; K::Int=1,
                                 m=fill(1.0 / K, K), β=0.4, κ=0.003, γ=1 / 7,
                                 c_ν=0.015, c_I=1.0, c_λ=1.0, λS=0.9, λI=0.9, λR=0.9,
                                 w=Matrix{Float64}(LinearAlgebra.I, K, K), π0=nothing,
                                 η=0.0, follower=true, ξI=nothing,
                                 vacc_cost::Symbol=:linear, V::Real=1.0)
    π0m = π0 === nothing ? repeat([0.99 0.01 0.0], K, 1) : Matrix{Float64}(π0)
    λIv = _asvec(λI, K)
    return StrategicVaccinationMFG(K, _asvec(m, K), _asvec(β, K), _asvec(κ, K),
                                   _asvec(γ, K), _asvec(c_ν, K), _asvec(c_I, K),
                                   _asvec(c_λ, K),
                                   _asvec(λS, K), λIv, _asvec(λR, K), Matrix{Float64}(w),
                                   π0m,
                                   _asvec(η, K), _asbool(follower, K),
                                   ξI === nothing ? copy(λIv) : _asvec(ξI, K), vacc_cost,
                                   float(V))
end

"""
    StrategicVaccinationSolution

Equilibrium trajectories. `p` and `u` are `(n+1)`-length vectors of `K×3`
matrices (density and value), `αS` and `ν` are `n`-length vectors of `K`-vectors
(equilibrium socialization in S and vaccination rate), `ts` the time grid.
"""
struct StrategicVaccinationSolution
    p::Vector{Matrix{Float64}}
    u::Vector{Matrix{Float64}}
    αS::Vector{Vector{Float64}}
    ν::Vector{Vector{Float64}}
    ts::Vector{Float64}
    converged::Bool
    iterations::Int
    residual::Float64
    V::Float64
end

function StrategicVaccinationSolution(p, u, αS, ν, ts, converged, iterations, residual)
    return StrategicVaccinationSolution(p, u, αS, ν, ts, converged, iterations, residual,
                                        1.0)
end

"""Closed-form infected value `uᵏ_t(I) = (cᵏ_I/γᵏ)(1 − e^{−γᵏ(T−t)})` (no-waning case)."""
_uI_closed(model::StrategicVaccinationMFG, k, t, T) = (model.c_I[k] / model.γ[k]) *
                                                      (1 - exp(-model.γ[k] * (T - t)))

"""Socialization target τ_S in state S: the guideline λ^S (follower) or 1 (indifferent)."""
_soc_target(model::StrategicVaccinationMFG, k) = model.follower[k] ? model.λS[k] : 1.0

"""Average infected socialization entering Z: λ^I (follower) or ξ_I (indifferent)."""
_alphabar_I(model::StrategicVaccinationMFG, k) = model.follower[k] ? model.λI[k] :
                                                 model.ξI[k]

"""Infection pressure `Zᵏ = Σ_l w(k,l) ᾱ^l(I) p^l(I) m^l`."""
function _Z(model::StrategicVaccinationMFG, p::AbstractMatrix)
    return [sum(model.w[k, l] * _alphabar_I(model, l) * p[l, _SV_I] * model.m[l]
                for l in 1:(model.K))
            for k in 1:(model.K)]
end

"""Equilibrium socialization in S, clamped to [0,1]."""
function _alpha_S(model::StrategicVaccinationMFG, k, Zk, uS, uI)
    return clamp(_soc_target(model, k) + model.β[k] * Zk * (uS - uI) / (2 * model.c_λ[k]),
                 0.0, 1.0)
end

"""Equilibrium vaccination rate: bang-bang (linear cost) or interior (quadratic cost)."""
function _nu(model::StrategicVaccinationMFG, k, uS, uR)
    d = uS - uR
    if model.vacc_cost == :quadratic
        clamp(model.κ[k] * d / (2 * model.c_ν[k]), 0.0, model.V)
    else
        (model.κ[k] * d > model.c_ν[k]) ? model.V : 0.0
    end
end

"""Vaccination running cost `cᵏ_ν ν` (linear) or `cᵏ_ν ν²` (quadratic)."""
_vax_cost(model::StrategicVaccinationMFG, k, ν) = model.vacc_cost == :quadratic ?
                                                  model.c_ν[k] * ν^2 : model.c_ν[k] * ν

"""
    solve_strategic_vaccination(model; T=80.0, Δt=0.016, maxiter=500, tol=1e-9,
                                damping=0.5, verbose=false) -> StrategicVaccinationSolution

Solve the multi-population FBODE for the mean field Nash equilibrium via a damped
Picard forward–backward sweep. When there is no waning (`η ≡ 0`) the infected and
recovered value functions are taken in closed form (`u(I)` from eq. 10, `u(R)=0`)
and only `u(S)` is iterated; with waning, all three value functions are
integrated jointly backward.
"""
function solve_strategic_vaccination(model::StrategicVaccinationMFG;
                                     T::Float64=80.0, Δt::Float64=0.016, maxiter::Int=500,
                                     tol::Float64=1e-9,
                                     damping::Float64=0.5, verbose::Bool=false)
    K = model.K
    n = round(Int, T / Δt)
    ts = collect(range(0.0, T; length=n + 1))
    waning = any(model.η .> 0)

    # Value functions (uS, uI, uR) over time.
    uS = [zeros(K) for _ in 1:(n + 1)]
    uI = [zeros(K) for _ in 1:(n + 1)]
    uR = [zeros(K) for _ in 1:(n + 1)]
    if !waning
        for t in 1:(n + 1), k in 1:K
            uI[t][k] = _uI_closed(model, k, ts[t], T)   # uR ≡ 0
        end
    end

    p = [zeros(K, 3) for _ in 1:(n + 1)]
    αS_traj = [zeros(K) for _ in 1:n]
    ν_traj = [zeros(K) for _ in 1:n]

    # Forward density sweep using the current value functions to set controls.
    function forward!()
        p[1] .= model.π0
        for t in 1:n
            Z = _Z(model, p[t])
            for k in 1:K
                αk = _alpha_S(model, k, Z[k], uS[t][k], uI[t][k])
                νk = _nu(model, k, uS[t][k], uR[t][k])
                αS_traj[t][k] = αk
                ν_traj[t][k] = νk
                pS, pI, pR = p[t][k, _SV_S], p[t][k, _SV_I], p[t][k, _SV_R]
                inf = model.β[k] * αk * Z[k] * pS
                vac = model.κ[k] * νk * pS
                rec = model.γ[k] * pI
                wan = model.η[k] * pR
                p[t + 1][k, _SV_S] = pS + Δt * (-inf - vac + wan)
                p[t + 1][k, _SV_I] = pI + Δt * (inf - rec)
                p[t + 1][k, _SV_R] = pR + Δt * (rec + vac - wan)
            end
        end
    end

    converged = false
    iter = 0
    residual = Inf
    prev_diff = Inf
    stall = 0
    for it in 1:maxiter
        iter = it
        forward!()

        # Backward value sweep.
        uS_new = [zeros(K) for _ in 1:(n + 1)]
        uI_new = waning ? [zeros(K) for _ in 1:(n + 1)] : uI
        uR_new = waning ? [zeros(K) for _ in 1:(n + 1)] : uR
        for t in n:-1:1
            Z = _Z(model, p[t])
            for k in 1:K
                uSx = uS_new[t + 1][k]
                uIx = uI_new[t + 1][k]
                uRx = uR_new[t + 1][k]
                αk = _alpha_S(model, k, Z[k], uSx, uIx)
                νk = _nu(model, k, uSx, uRx)
                duS = model.β[k] * αk * Z[k] * (uSx - uIx) +
                      model.κ[k] * νk * (uSx - uRx) -
                      model.c_λ[k] * (_soc_target(model, k) - αk)^2 -
                      _vax_cost(model, k, νk)
                uS_new[t][k] = uSx - duS * Δt
                if waning
                    duI = model.γ[k] * (uIx - uRx) - model.c_I[k]
                    duR = model.η[k] * (uRx - uSx)
                    uI_new[t][k] = uIx - duI * Δt
                    uR_new[t][k] = uRx - duR * Δt
                end
            end
        end

        diff = maximum(maximum(abs.(uS_new[t] .- uS[t])) for t in 1:(n + 1))
        if waning
            diff = max(diff,
                       maximum(maximum(abs.(uI_new[t] .- uI[t])) for t in 1:(n + 1)),
                       maximum(maximum(abs.(uR_new[t] .- uR[t])) for t in 1:(n + 1)))
        end
        for t in 1:(n + 1)
            uS[t] .= (1 - damping) .* uS[t] .+ damping .* uS_new[t]
            if waning
                uI[t] .= (1 - damping) .* uI[t] .+ damping .* uI_new[t]
                uR[t] .= (1 - damping) .* uR[t] .+ damping .* uR_new[t]
            end
        end
        residual = diff
        if verbose && (it <= 5 || it % 50 == 0)
            @printf("  SV iter %4d: max|Δu| = %.4e\n", it, diff)
        end
        if diff < tol
            converged = true
            break
        end
        # Bang-bang plateau: in linear-cost vaccination, discrete single-cell flips can
        # produce a small constant residual plateau (~O(Δt)). Only declare converged if
        # the plateau is genuinely small (bounded by 50 * Δt or 1e-2).
        if abs(diff - prev_diff) <= 1e-12 * max(1.0, diff) && diff <= max(1e-2, 50.0 * Δt)
            stall += 1
            if stall >= 5
                converged = true
                break
            end
        else
            stall = 0
        end
        prev_diff = diff
    end

    # Assemble value matrices and a final forward pass consistent with the fixed point.
    u = [zeros(K, 3) for _ in 1:(n + 1)]
    for t in 1:(n + 1), k in 1:K
        u[t][k, _SV_S] = uS[t][k]
        u[t][k, _SV_I] = uI[t][k]
        u[t][k, _SV_R] = uR[t][k]
    end
    forward!()

    return StrategicVaccinationSolution(p, u, αS_traj, ν_traj, ts, converged, iter,
                                        residual, model.V)
end

"""
    sv_jump_time(sol, k; threshold=0.5 * sol.V) -> Float64

Vaccination jump time for group `k`: the first time the bang-bang control `νᵏ`
switches from `>= threshold` to `< threshold` (default `0.5 * sol.V`). Returns
`0.0` if the group never vaccinates above `threshold`, and `sol.ts[end]` if it never stops.
"""
function sv_jump_time(sol::StrategicVaccinationSolution, k::Int;
                      threshold::Union{Nothing,Real}=nothing)
    ν = sol.ν
    n = length(ν)
    thresh = threshold === nothing ? 0.5 * sol.V : Float64(threshold)
    ν[1][k] < thresh && return 0.0
    for t in 1:n
        if ν[t][k] < thresh
            return sol.ts[t]
        end
    end
    return sol.ts[end]
end

"""
    sv_count_jumps(sol, k; threshold=0.5 * sol.V) -> Int

Number of switches in the bang-bang vaccination control `νᵏ` across `threshold`
(default `0.5 * sol.V`).
"""
function sv_count_jumps(sol::StrategicVaccinationSolution, k::Int;
                        threshold::Union{Nothing,Real}=nothing)
    ν = sol.ν
    thresh = threshold === nothing ? 0.5 * sol.V : Float64(threshold)
    jumps = 0
    for t in 2:length(ν)
        (ν[t][k] >= thresh) != (ν[t - 1][k] >= thresh) && (jumps += 1)
    end
    return jumps
end

"""
    strategic_vaccination_datainformed(; λI=0.9) -> StrategicVaccinationMFG

The data-informed three-group (low/middle/high income) bang-bang experiment
(arXiv:2604.22946, Table 2/3). T = 80, Δt = 0.016, linear vaccination cost.
"""
function strategic_vaccination_datainformed(; λI=0.9)
    w = [1.0 0.925 0.925; 0.925 1.0 0.925; 0.925 0.925 1.0]
    return StrategicVaccinationMFG(; K=3,
                                   m=[0.3224, 0.3164, 0.3612],
                                   β=[0.40, 0.35, 0.30],
                                   κ=[0.003, 0.003, 0.003],
                                   γ=[1 / 7, 1 / 7, 1 / 7],
                                   c_ν=[0.015, 0.013, 0.009],
                                   c_I=[1.05, 1.00, 0.80],
                                   c_λ=[1.0, 1.0, 1.0],
                                   λS=[0.9, 0.9, 0.9],
                                   λI=[λI, λI, λI],
                                   λR=[0.9, 0.9, 0.9],
                                   w=w,
                                   π0=[0.99 0.01 0.0; 0.99 0.01 0.0; 0.99 0.01 0.0])
end

"""
    strategic_vaccination_single(; β, κ, γ, c_ν, c_I, c_λ, λS, λI, π0) -> StrategicVaccinationMFG

A single-population (K=1) instance reproducing the paper's single-population
experiment (reference notebook `BangBangEXP.ipynb`, cell 2): `β=0.4, γ=1/7,
κ=0.005, c_ν=0.001, c_I=c_λ=1, λ=0.9`, giving threshold `c_ν/κ = 0.2` and the
reported jump time `t* ≈ 63.5` (with `u(S)` peaking ≈ 4.83) on `T=80`.
"""
function strategic_vaccination_single(; β=0.4, κ=0.005, γ=1 / 7, c_ν=0.001, c_I=1.0,
                                      c_λ=1.0, λS=0.9, λI=0.9, π0=(0.99, 0.01, 0.0))
    return StrategicVaccinationMFG(; K=1, m=[1.0], β=β, κ=κ, γ=γ, c_ν=c_ν, c_I=c_I, c_λ=c_λ,
                                   λS=λS, λI=λI, λR=λS, w=fill(1.0, 1, 1),
                                   π0=reshape(collect(Float64, π0), 1, 3))
end

"""
    strategic_vaccination_incorp() -> StrategicVaccinationMFG

The six-group survey-calibrated experiment of Liu et al. (2025),
"Incorporating Authority Perception, Economic Status, and Behavioral Response"
(arXiv:2512.23188; reference notebook `mfg_soc_vaxx.ipynb`). Groups are ordered
`[LF, MF, HF, LI, MI, HI]` (three authority *followers*, then three
*indifferents*), with **quadratic** vaccination cost (smooth interior `ν`) and
**waning immunity** `η = 1/250`. T = 100.
"""
function strategic_vaccination_incorp()
    graphon = [1.00 0.95 0.95 0.95 0.90 0.90;
               0.95 1.00 0.95 0.90 0.95 0.90;
               0.95 0.95 1.00 0.90 0.90 0.95;
               0.95 0.90 0.90 1.00 0.95 0.95;
               0.90 0.95 0.90 0.95 1.00 0.95;
               0.90 0.90 0.95 0.95 0.95 1.00]
    π0 = repeat([0.99 0.01 0.0], 6, 1)
    return StrategicVaccinationMFG(; K=6,
                                   m=[0.1473, 0.1509, 0.1859, 0.1751, 0.1655, 0.1753],
                                   β=[0.4, 0.35, 0.3, 0.4, 0.35, 0.3],
                                   κ=[0.03, 0.03, 0.03, 0.03, 0.03, 0.03],
                                   γ=fill(1 / 7, 6),
                                   c_ν=[1.4, 1.2, 0.8, 1.6, 1.4, 1.0],
                                   c_I=[1.05, 1.0, 0.8, 1.05, 1.0, 0.8],
                                   c_λ=fill(1.0, 6),
                                   λS=[0.9, 0.8, 0.7, 0.6, 0.5, 0.4],
                                   λI=[0.9, 0.8, 0.7, 0.6, 0.5, 0.4],
                                   λR=[0.9, 0.8, 0.7, 0.6, 0.5, 0.4],
                                   w=graphon,
                                   π0=π0,
                                   η=fill(1 / 250, 6),
                                   follower=[true, true, true, false, false, false],
                                   ξI=fill(0.97, 6),
                                   vacc_cost=:quadratic,
                                   V=1.0)
end
