#=
Institutions: composable policy levers acting as endomorphisms on game/epidemic models
and subtyping `EcologicalInterfaces.AbstractEcologicalAction`.
=#

function _remodel(m::StrategicVaccinationMFG; c_ν=m.c_ν, c_I=m.c_I, c_λ=m.c_λ,
                  λS=m.λS, λI=m.λI, λR=m.λR, ξI=m.ξI, κ=m.κ, β=m.β, γ=m.γ,
                  η=m.η, vacc_cost=m.vacc_cost, V=m.V)
    return StrategicVaccinationMFG(m.K, m.m, β, κ, γ, c_ν, c_I, c_λ, λS, λI, λR,
                                   m.w, m.π0, η, m.follower, ξI, vacc_cost, V)
end

_groups(m, groups) = groups === nothing ? (1:(m.K)) : groups

"""
    Institution{F} <: AbstractEcologicalAction

A composable policy lever represented as a model endomorphism `m -> m'`.
Apply by calling `inst(m)`, [`apply_institution`](@ref)`(inst, m)`, or via
`EcologicalInterfaces.apply_action(m, inst)`; compose with [`compose_institutions`](@ref)
or `i1 ⋅ i2` (using `Catlab.⋅`, avoiding any clash with `Catlab.⊕`).
"""
struct Institution{F} <: AbstractEcologicalAction
    f::F
end

(inst::Institution)(m) = inst.f(m)

"""
    apply_institution(inst::Institution, m)

Apply policy institution `inst` to model `m`. Also accessible as `inst(m)` and via
`EcologicalInterfaces.apply_action(m, inst)`.
"""
apply_institution(inst::Institution, m) = inst.f(m)

# Unexported compatibility alias (avoids export clash with FiniteKernels/MarkovCategories/CID `apply`)
const apply = apply_institution

EcologicalInterfaces.apply_action(m, inst::Institution) = inst.f(m)

"""The identity institution (left and right unit for [`compose_institutions`](@ref) and `⋅`)."""
const identity_institution = Institution(identity)

"""
    compose_institutions(i1::Institution, i2::Institution) -> Institution
    i1 ⋅ i2

Compose two institutions sequentially: apply `i1` then `i2`. Associative with
[`identity_institution`](@ref) as unit.
"""
compose_institutions(i1::Institution, i2::Institution) = Institution(m -> i2.f(i1.f(m)))

(⋅)(i1::Institution, i2::Institution) = compose_institutions(i1, i2)

"""
    vaccination_subsidy(; rate=0.5, groups=nothing) -> Institution

Subsidise vaccination: multiply vaccination cost `c_ν` by `1 - rate` (`rate ∈ [0, 1]`)
for the selected groups (`nothing` targets all groups).
"""
function vaccination_subsidy(; rate::Real=0.5, groups=nothing)
    r = Float64(rate)
    (0.0 <= r <= 1.0) || throw(ArgumentError("subsidy rate must lie in [0, 1], got $rate"))
    return Institution(m -> begin
                           c_ν = copy(m.c_ν)
                           for k in _groups(m, groups)
                               c_ν[k] *= (1.0 - r)
                           end
                           _remodel(m; c_ν=c_ν)
                       end)
end

"""
    distancing_guideline(; level=0.7, groups=nothing) -> Institution

Issue a social-distancing guideline setting susceptible socialization target `λS` to
`level ∈ [0, 1]` for the selected groups.
"""
function distancing_guideline(; level::Real=0.7, groups=nothing)
    lv = Float64(level)
    (0.0 <= lv <= 1.0) ||
        throw(ArgumentError("distancing guideline level must lie in [0, 1], got $level"))
    return Institution(m -> begin
                           λS = copy(m.λS)
                           for k in _groups(m, groups)
                               λS[k] = lv
                           end
                           _remodel(m; λS=λS)
                       end)
end

"""
    information_campaign(; factor=1.25, groups=nothing) -> Institution

Raise or scale risk perception by multiplying infection cost `c_I` by `factor >= 0`
for the selected groups.
"""
function information_campaign(; factor::Real=1.25, groups=nothing)
    fac = Float64(factor)
    fac >= 0.0 ||
        throw(ArgumentError("information campaign factor must be >= 0, got $factor"))
    return Institution(m -> begin
                           c_I = copy(m.c_I)
                           for k in _groups(m, groups)
                               c_I[k] *= fac
                           end
                           _remodel(m; c_I=c_I)
                       end)
end
