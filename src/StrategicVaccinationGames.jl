#=
StrategicVaccinationGames: the *higher-level categorical representation* of the
Liu & Dayanıklı (2026) strategic-vaccination/socialization MFG, and its lowering
to the executable FBODE solver in `StrategicVaccination.jl`.

The model is presented as a compositional **game net** (`CostGameNet`): an SIR
compartmental Petri net with a vaccination transition, two strategic decisions
(socialization and vaccination) wired to the transitions they modify, and the
representable cost terms. This places the paper's model inside the package's
categorical schema layer, where it inherits `⋅`/`⊗` composition, `to_open_game`,
and code generation (`generate_vectorfield`).

## How the schema encodes the dynamics

For a single group with self-coupling `w` and group size `m`, the infection
pressure is `Z = w·λ^I·p(I)·m`, so the S→I rate is `β·α(S)·Z·p(S) =
(β·w·λ^I·m)·α(S)·p(S)·p(I)`. This is exactly mass action on `S + I → I + I` with

  * base rate `β·w·λ^I·m`,
  * the socialization control `α(S)` entering as a `:scaling` modifier,

so the schema's `generate_vectorfield` reproduces the solver's forward density
dynamics. Vaccination `S → R` carries base rate `κ` with the bang-bang control
`ν` as a `:direct` modifier; recovery `I → R` has rate `γ`.

## What lives where

The *dynamics, players, decisions and control links* are fully categorical (in
the `CostGameNet`). The socialization-deviation cost `c_λ(λ^S−α)²` and the linear
vaccination cost `c_ν·ν` are outside the current schema cost vocabulary
(`:linear_state`/`:quadratic_state`/`:quadratic_control`), so they — together with
the value-function / FOC structure and the mean-field coupling `Z` — are carried
by the lowered `StrategicVaccinationMFG`. `StrategicVaccinationGame` bundles the
two, and `to_strategic_vaccination_mfg` is the lowering functor.
=#

"""
    StrategicVaccinationGame

A higher-level categorical presentation of one group of the strategic
vaccination/socialization MFG: a `CostGameNet` `net` (the compositional dynamics
+ decisions + control links) paired with the lowered `model`
(`StrategicVaccinationMFG`) that carries the full cost/value/coupling data.
"""
struct StrategicVaccinationGame
    net::CostGameNet
    model::StrategicVaccinationMFG
    group::Int
end

"""
    strategic_vaccination_game_net(; β, λI, κ, γ, c_I, w=1.0, m=1.0, S0=0.99, I0=0.01)
        -> CostGameNet

Build the `CostGameNet` schema for a single group of the strategic-vaccination
model. Compartments `S, I, R`; transitions `infection` (S+I→I+I, base rate
`β·w·λI·m`), `vaccinate` (S→R, rate `κ`), `recovery` (I→R, rate `γ`); player
`:individual` with decisions `:socialization` (scaling the infection rate) and
`:vaccination` (scaling the vaccination rate); the representable `infection` cost
`c_I` on `I`.
"""
function strategic_vaccination_game_net(; β::Float64=0.4, λI::Float64=0.9,
                                        κ::Float64=0.003, γ::Float64=1 / 7,
                                        c_I::Float64=1.0, η::Float64=0.0,
                                        w::Float64=1.0, m::Float64=1.0, S0::Float64=0.99,
                                        I0::Float64=0.01)
    dg = DynamicGameNet([:S, :I, :R])
    add_player!(dg, :individual)
    add_decision!(dg, :socialization, :individual; observes=[:I], actions=[:α])
    add_decision!(dg, :vaccination, :individual; observes=[:S], actions=[:ν])

    # Infection pressure constant β·w·λI·m folded into the base rate; the
    # susceptible's socialization α(S) scales it (mass action supplies p(S)·p(I)).
    add_transition!(dg, :infection, β * w * λI * m, [:S, :I], [:I, :I])
    add_transition!(dg, :vaccinate, κ, [:S], [:R])
    add_transition!(dg, :recovery, γ, [:I], [:R])
    η > 0 && add_transition!(dg, :waning, η, [:R], [:S])   # waning immunity (companion model)

    add_control_link!(dg, :socialization, :infection; modifier=:scaling)
    add_control_link!(dg, :vaccination, :vaccinate; modifier=:direct)

    set_initial!(dg, :S, S0)
    set_initial!(dg, :I, I0)
    set_initial!(dg, :R, 1.0 - S0 - I0)

    cg = CostGameNet(dg)
    add_cost!(cg, :infection_cost, :individual, :linear_state, :I, c_I)
    return cg
end

"""
    strategic_vaccination_game(model::StrategicVaccinationMFG; group=1) -> StrategicVaccinationGame

Build the categorical game-net presentation of `group` of `model`. The infection
pressure constant uses `w(group,group)`, `λ^{group,I}` and `m^{group}`.
"""
function strategic_vaccination_game(model::StrategicVaccinationMFG; group::Int=1)
    k = group
    net = strategic_vaccination_game_net(; β=model.β[k], λI=_alphabar_I(model, k),
                                         κ=model.κ[k], γ=model.γ[k],
                                         c_I=model.c_I[k], η=model.η[k], w=model.w[k, k],
                                         m=model.m[k],
                                         S0=model.π0[k, 1], I0=model.π0[k, 2])
    return StrategicVaccinationGame(net, model, k)
end

"""
    to_strategic_vaccination_mfg(g::StrategicVaccinationGame) -> StrategicVaccinationMFG

Lowering functor: recover the executable FBODE model carried by the categorical
game. (The dynamics are also recoverable from `generate_vectorfield(g.net)`; the
cost/value/coupling data lives in the returned `StrategicVaccinationMFG`.)
"""
to_strategic_vaccination_mfg(g::StrategicVaccinationGame) = g.model

"""
    strategic_vaccination_forward(g::StrategicVaccinationGame) -> Function

The lowered forward density dynamics `(p, [α, ν], t) -> dp` generated from the
categorical net — i.e. `generate_vectorfield(g.net)`. For a single group this
agrees pointwise with the FBODE forward sweep in `solve_strategic_vaccination`.
"""
strategic_vaccination_forward(g::StrategicVaccinationGame) = generate_vectorfield(g.net)

# ============================================================================
# GRAPHON COMPOSITION: the multi-population model as ⊗ of per-group games + wiring
# ============================================================================

"""
    tensor_game_nets(nets, labels) -> CostGameNet

The K-fold parallel (monoidal) product `⊗` of the `CostGameNet`s in `nets`, with
each net's states / transitions / decisions / players / costs prefixed by the
corresponding `labels[k]`. Generalizes the binary `⊗` (`compose_games_parallel`)
to a clean K-way product with explicit per-group labels (no `pop1_pop1_…` nesting).
"""
function tensor_game_nets(nets::Vector{CostGameNet}, labels::Vector{Symbol})
    length(nets) == length(labels) ||
        throw(GameInterfaceMismatchError("tensor_game_nets",
                                         "nets ($(length(nets))) and labels ($(length(labels))) must have equal length"))
    pre(lab, x) = Symbol(lab, :_, x)

    states = Symbol[]
    for (lab, net) in zip(labels, nets), s in net.dynamics.states
        push!(states, pre(lab, s))
    end
    dg = DynamicGameNet(states)
    for (lab, net) in zip(labels, nets)
        d = net.dynamics
        for p in game_players(d)
            add_player!(dg, pre(lab, p))
        end
        for tr in d.transitions
            add_transition!(dg, pre(lab, tr.name), tr.rate,
                            [pre(lab, s) for s in tr.inputs],
                            [pre(lab, s) for s in tr.outputs])
        end
        for dec in d.form.decisions
            add_decision!(dg, pre(lab, dec.name), pre(lab, dec.player);
                          observes=[pre(lab, o) for o in dec.observes],
                          actions=[pre(lab, a) for a in dec.actions])
        end
        for cl in d.control_links
            add_control_link!(dg, pre(lab, cl.decision), pre(lab, cl.transition);
                              modifier=cl.modifier)
        end
        for (s, v) in d.initial
            dg.initial[pre(lab, s)] = v
        end
    end
    cg = CostGameNet(dg)
    for (lab, net) in zip(labels, nets)
        for ct in net.costs
            add_cost!(cg, pre(lab, ct.name), pre(lab, ct.player), ct.type,
                      pre(lab, ct.target), ct.weight)
        end
    end
    return cg
end

"""
    StrategicVaccinationGraphon

The multi-population strategic-vaccination MFG presented categorically as the
K-fold tensor product of per-group games together with a **graphon coupling**.

- `groups`  : the per-group `StrategicVaccinationGame`s.
- `product` : their K-fold `⊗`-composition (`tensor_game_nets`), a single
  `CostGameNet` over the disjoint union of per-group states `gᵏ_S, gᵏ_I, gᵏ_R`.
  Its `generate_vectorfield` gives the *local* (within-group) dynamics, including
  each group's diagonal self-coupling `w(k,k)`.
- `w`, `m`, `αbarI` : the graphon wiring — the K×K contact matrix, group sizes,
  and average infected socialization `ᾱ^l(I)`, which route every group's infection
  pressure `Zᵏ = Σ_l w(k,l) ᾱ^l(I) p^l(I) m^l` across groups. This is the
  "undirected composition via resource sharing" the README flags as the part the
  plain `⊗` does not supply.

`graphon_forward` lowers `product ⊗-composition + graphon wiring` to the full
coupled vector field, which equals the monolithic `solve_strategic_vaccination`
forward dynamics.
"""
struct StrategicVaccinationGraphon
    groups::Vector{StrategicVaccinationGame}
    product::CostGameNet
    labels::Vector{Symbol}
    w::Matrix{Float64}
    m::Vector{Float64}
    αbarI::Vector{Float64}
    model::StrategicVaccinationMFG
end

"""
    strategic_vaccination_graphon(model; labels=[:g1,…,:gK]) -> StrategicVaccinationGraphon

Build the graphon presentation of `model`: one `strategic_vaccination_game` per
group, their K-fold `⊗`-product, and the graphon coupling `(w, m, ᾱ(I))`.
"""
function strategic_vaccination_graphon(model::StrategicVaccinationMFG;
                                       labels::Vector{Symbol}=[Symbol(:g, k)
                                                               for k in 1:(model.K)])
    groups = [strategic_vaccination_game(model; group=k) for k in 1:(model.K)]
    product = tensor_game_nets([g.net for g in groups], labels)
    αbarI = [_alphabar_I(model, k) for k in 1:(model.K)]
    return StrategicVaccinationGraphon(groups, product, labels, model.w, model.m, αbarI,
                                       model)
end

"""
    to_strategic_vaccination_mfg(gg::StrategicVaccinationGraphon) -> StrategicVaccinationMFG

Lowering functor: the executable model carried by the graphon presentation.
"""
to_strategic_vaccination_mfg(gg::StrategicVaccinationGraphon) = gg.model

"""
    graphon_pressure(gg, P) -> Vector

The infection pressures `Zᵏ = Σ_l w(k,l) ᾱ^l(I) p^l(I) m^l` for the K×3 density
matrix `P` (row `k` = `(p^k_S, p^k_I, p^k_R)`).
"""
function graphon_pressure(gg::StrategicVaccinationGraphon, P::AbstractMatrix)
    K = gg.model.K
    return [sum(gg.w[k, l] * gg.αbarI[l] * P[l, 2] * gg.m[l] for l in 1:K) for k in 1:K]
end

"""
    graphon_forward(gg) -> Function

The coupled forward density dynamics `(Pflat, uflat, t) -> dPflat`, where `Pflat`
is the flattened K×3 density `[g1_S, g1_I, g1_R, g2_S, …]` and `uflat` the
flattened controls `[α₁, ν₁, α₂, ν₂, …]` (the ordering of `product`'s states and
decisions). It is the **local product-net vector field plus the off-diagonal
graphon correction**:

    dP = generate_vectorfield(gg.product)(Pflat, uflat, t)         # local + diagonal w(k,k)
    dP[Sᵏ] -= βᵏ αᵏ p^k_S · Σ_{l≠k} w(k,l) ᾱ^l(I) p^l(I) m^l       # off-diagonal coupling
    dP[Iᵏ] += (same)

This reproduces the monolithic `solve_strategic_vaccination` forward sweep, so the
graphon presentation lowers consistently to the executable solver.
"""
function graphon_forward(gg::StrategicVaccinationGraphon)
    model = gg.model
    K = model.K
    local_vf = generate_vectorfield(gg.product)
    return (Pflat, uflat, t) -> begin
        dP = local_vf(Pflat, uflat, t)
        for k in 1:K
            pSk = Pflat[3 * (k - 1) + 1]
            αk = uflat[2 * (k - 1) + 1]
            offdiag = sum(l == k ? 0.0 :
                          gg.w[k, l] * gg.αbarI[l] * Pflat[3 * (l - 1) + 2] * gg.m[l]
                          for l in 1:K)
            extra = model.β[k] * αk * offdiag * pSk
            dP[3 * (k - 1) + 1] -= extra   # dS^k
            dP[3 * (k - 1) + 2] += extra   # dI^k
        end
        dP
    end
end
