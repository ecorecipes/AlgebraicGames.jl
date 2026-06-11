#=
Institutions: public-health policy levers as **composable institutions** that
wrap an inner epidemic mean field game (Bridge 4). Following the compositional-
institutions view (Frey–Hedges–Tan–Zahn), a policy is a model endomorphism
`StrategicVaccinationMFG → StrategicVaccinationMFG` — it changes the incentive
landscape (vaccination cost, distancing guideline, perceived risk) while leaving
the inner mean-field equilibrium semantics intact. Institutions compose (function
composition), with the identity institution as a unit; the welfare effect of a
lever is then read off by re-solving the wrapped model.
=#

# Rebuild a model with selected fields overridden (the struct is immutable).
function _remodel(m::StrategicVaccinationMFG; c_ν=m.c_ν, c_I=m.c_I, c_λ=m.c_λ,
                  λS=m.λS, λI=m.λI, λR=m.λR, ξI=m.ξI, κ=m.κ, β=m.β, γ=m.γ,
                  η=m.η, vacc_cost=m.vacc_cost, V=m.V)
    StrategicVaccinationMFG(m.K, m.m, β, κ, γ, c_ν, c_I, c_λ, λS, λI, λR,
                            m.w, m.π0, η, m.follower, ξI, vacc_cost, V)
end

_groups(m, groups) = groups === nothing ? (1:m.K) : groups

"""
    Institution

A public-health policy lever as a model endomorphism. Apply with `apply(inst, m)`
or by calling `inst(m)`; compose with [`compose_institutions`](@ref) / `⊕`.
"""
struct Institution
    f::Function
end

(inst::Institution)(m::StrategicVaccinationMFG) = inst.f(m)

"""Apply an institution to a model."""
apply(inst::Institution, m::StrategicVaccinationMFG) = inst.f(m)

"""The identity institution (unit for `⊕`)."""
const identity_institution = Institution(identity)

"""
    compose_institutions(i1, i2) -> Institution
    i1 ⊕ i2

Compose two institutions: apply `i1` then `i2`. Associative, with
`identity_institution` as a unit.
"""
compose_institutions(i1::Institution, i2::Institution) = Institution(m -> i2.f(i1.f(m)))
const ⊕ = compose_institutions

"""
    vaccination_subsidy(; rate=0.5, groups=nothing) -> Institution

Subsidise vaccination: multiply the (linear or quadratic) vaccination cost `c_ν`
by `1 - rate` for the selected groups (all groups if `groups === nothing`).
"""
function vaccination_subsidy(; rate::Float64=0.5, groups=nothing)
    Institution(m -> begin
        c_ν = copy(m.c_ν)
        for k in _groups(m, groups); c_ν[k] *= (1 - rate); end
        _remodel(m; c_ν=c_ν)
    end)
end

"""
    distancing_guideline(; level=0.7, groups=nothing) -> Institution

Issue a (stricter) social-distancing guideline: set the susceptible-state
socialization guideline `λS` to `level` for the selected groups.
"""
function distancing_guideline(; level::Float64=0.7, groups=nothing)
    Institution(m -> begin
        λS = copy(m.λS)
        for k in _groups(m, groups); λS[k] = level; end
        _remodel(m; λS=λS)
    end)
end

"""
    information_campaign(; factor=1.25, groups=nothing) -> Institution

Raise risk perception: scale the infection cost `c_I` by `factor` for the
selected groups (agents act as if infection is more costly).
"""
function information_campaign(; factor::Float64=1.25, groups=nothing)
    Institution(m -> begin
        c_I = copy(m.c_I)
        for k in _groups(m, groups); c_I[k] *= factor; end
        _remodel(m; c_I=c_I)
    end)
end
