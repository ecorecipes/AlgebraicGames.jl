#=
Ethical Epidemics: quantifying individual and collective compliance benefits.

Implements the mathematical framework from Roberts, Jamrozik, Heriot, Selgelid, & Miller (2023),
"Mathematical models facilitate ethical policy making by quantifying impact
of compliance with public health measures" (Science Advances 9, eabn7153).

The key insight is that epidemic control measures exhibit *synergy*:
per-individual benefit increases with compliance. Conversely, at high
transmission, *overdetermination* (multiple sufficient causes of infection)
reduces the marginal impact of individual actions.

Three interventions are analysed:
  1. Border quarantine — preventing epidemic establishment
  2. Post-infection isolation — reducing onward transmission
  3. Vaccination/prophylaxis — preventing infection (protects self + others)

Each is framed as a compliance game where the gap between Nash equilibrium
and social optimum quantifies the free-riding loss (Price of Anarchy).
=#

# ═══════════════════════════════════════════════════════════════════════════
# Offspring distributions and probability generating functions
# ═══════════════════════════════════════════════════════════════════════════

"""
    OffspringDistribution

Abstract type for the offspring (secondary infection count) distribution.
Each concrete subtype must implement `pgf(d, x)` (probability generating
function) and `mean_Rc(d)` (the reproduction number under control).
"""
abstract type OffspringDistribution end

"""
    PoissonOffspring(Rc)

Poisson offspring distribution with mean `Rc`. Superspreading is negligible.

PGF: μ(x) = exp[Rc(x − 1)]
"""
struct PoissonOffspring <: OffspringDistribution
    Rc::Float64
    function PoissonOffspring(Rc::Real)
        Rc >= 0 || throw(ArgumentError("Rc must be non-negative"))
        return new(Float64(Rc))
    end
end

"""
    NegBinomialOffspring(Rc, κ)

Negative binomial offspring distribution with mean `Rc` and dispersion `κ`.
Smaller `κ` → more superspreading. The paper uses κ = 0.16 for SARS.

PGF: μ(x) = (κ / (κ + Rc − Rc x))^κ
"""
struct NegBinomialOffspring <: OffspringDistribution
    Rc::Float64
    κ::Float64
    function NegBinomialOffspring(Rc::Real, κ::Real)
        Rc >= 0 || throw(ArgumentError("Rc must be non-negative"))
        κ > 0 || throw(ArgumentError("κ must be positive"))
        return new(Float64(Rc), Float64(κ))
    end
end

"""Return the reproduction number under control for a distribution."""
mean_Rc(d::PoissonOffspring) = d.Rc
mean_Rc(d::NegBinomialOffspring) = d.Rc

"""Probability generating function μ(x) = E[x^k] for the offspring distribution."""
pgf(d::PoissonOffspring, x) = exp(d.Rc * (x - 1))
pgf(d::NegBinomialOffspring, x) = (d.κ / (d.κ + d.Rc - d.Rc * x))^d.κ

# ═══════════════════════════════════════════════════════════════════════════
# Core epidemic calculations
# ═══════════════════════════════════════════════════════════════════════════

"""
    attack_rate(Rc; tol=1e-12, maxiter=10_000) -> Float64

Compute the final size (attack rate) A from the implicit equation
    A = 1 − exp(−Rc A)
for the standard SIR model with homogeneous mixing.

Returns 0.0 for Rc ≤ 1 (no epidemic). For Rc > 1, uses fixed-point
iteration on the *survival probability* β = 1 − A, initialised near 0
to find the non-trivial root.
"""
function attack_rate(Rc::Real; tol::Real = 1.0e-12, maxiter::Int = 10_000)
    Rc = Float64(Rc)
    Rc <= 1.0 && return 0.0

    # Solve β = exp(-Rc(1-β)) for β ∈ (0, 1), starting near 0
    β = exp(-Rc)  # good initial guess: survival if all infected
    for _ in 1:maxiter
        β_new = exp(-Rc * (1.0 - β))
        abs(β_new - β) < tol && return 1.0 - β_new
        β = β_new
    end
    return 1.0 - β
end

"""
    epidemic_probability(d::OffspringDistribution; tol=1e-12, maxiter=10_000)

Probability that a single introduction causes an epidemic (i.e., the outbreak
does not go extinct). Computed from the PGF extinction probability:
    q = μ(q)
where q is the smallest non-negative fixed point of the PGF.
Returns P = 1 − q.

For Rc ≤ 1, returns 0.0 (certain extinction).
"""
function epidemic_probability(
        d::OffspringDistribution; tol::Real = 1.0e-12,
        maxiter::Int = 10_000
    )
    mean_Rc(d) <= 1.0 && return 0.0

    # Iterate q_{n+1} = μ(q_n) starting from q = 0 (converges to smallest root)
    q = 0.0
    for _ in 1:maxiter
        q_new = pgf(d, q)
        abs(q_new - q) < tol && return 1.0 - q_new
        q = q_new
    end
    return 1.0 - q
end

"""
    final_reproduction_number(Rc) -> Float64

R∞ = Rc × (1 − A), the effective reproduction number at the end of the
epidemic. Always ≤ 1 for Rc > 1 (herd immunity condition).
"""
function final_reproduction_number(Rc::Real)
    A = attack_rate(Rc)
    return Float64(Rc) * (1.0 - A)
end

# ═══════════════════════════════════════════════════════════════════════════
# Individual-level benefit functions
# ═══════════════════════════════════════════════════════════════════════════

"""
    averted_by_isolation(Rc) -> Float64

F(Rc): expected number of infections averted when a single newly-infected
individual isolates perfectly (causes 0 transmissions), after accounting
for overdetermination.

  - Rc ≤ 0: returns 0.0
  - 0 < Rc < 1: F = Rc / (1 − Rc)
  - Rc = 1: returns Inf (divergent benefit at threshold)
  - Rc > 1: F = R∞ / (1 − R∞) where R∞ = Rc(1−A)
"""
function averted_by_isolation(Rc::Real)
    Rc = Float64(Rc)
    Rc <= 0.0 && return 0.0
    if Rc < 1.0
        return Rc / (1.0 - Rc)
    elseif Rc == 1.0
        return Inf
    else
        R_inf = final_reproduction_number(Rc)
        return R_inf / (1.0 - R_inf)
    end
end

"""
    averted_by_vaccination(Rc) -> NamedTuple

Expected infections averted when a single individual receives a perfectly
effective vaccine/prophylaxis (before knowing if they would be infected).

Returns `(total, direct, indirect)` where:
  - `direct` = A(Rc) — probability vaccine prevents own infection
  - `indirect` = A(Rc) × F(Rc) — expected averted descendant infections
  - `total` = direct + indirect = A(Rc) × [1 + F(Rc)]

For any Rc > 1, total ≥ 1 (a key paper result).
"""
function averted_by_vaccination(Rc::Real)
    Rc = Float64(Rc)
    A = attack_rate(Rc)
    F = averted_by_isolation(Rc)
    direct = A
    indirect = A * F
    total = A * (1.0 + F)
    return (; total, direct, indirect)
end

# ═══════════════════════════════════════════════════════════════════════════
# Intervention types
# ═══════════════════════════════════════════════════════════════════════════

"""
    Intervention

Abstract type for public health interventions. Subtypes:
  - `Quarantine` — border quarantine to prevent epidemic establishment
  - `Isolation` — isolation of infected individuals during an epidemic
  - `Vaccination` — vaccination or prophylaxis to prevent infection
"""
abstract type Intervention end

"""Border quarantine: isolating arrivals to prevent epidemic establishment."""
struct Quarantine <: Intervention end

"""Post-infection isolation: infected individuals isolate to prevent transmission."""
struct Isolation <: Intervention end

"""Vaccination/prophylaxis: preventing infection (protects self and others)."""
struct Vaccination <: Intervention end

# ═══════════════════════════════════════════════════════════════════════════
# Quarantine analysis (preventing epidemic establishment)
# ═══════════════════════════════════════════════════════════════════════════

"""
    quarantine_benefit(d, M, L) -> NamedTuple

Compute the reduction in epidemic probability when `L` out of `M` introduced
infected individuals successfully quarantine (cause 0 transmissions).

Each non-quarantining individual independently triggers an epidemic with
probability P (from `epidemic_probability(d)`).

Returns:
  - `baseline` — P(epidemic) with 0 quarantining out of M
  - `with_quarantine` — P(epidemic) with L quarantining
  - `reduction` — baseline − with_quarantine
  - `per_quarantiner` — reduction / L (average benefit per quarantiner)
  - `marginal` — benefit of one additional person quarantining
"""
function quarantine_benefit(d::OffspringDistribution, M::Int, L::Int)
    M >= 0 || throw(ArgumentError("M must be non-negative"))
    0 <= L <= M || throw(ArgumentError("L must satisfy 0 ≤ L ≤ M"))

    P = epidemic_probability(d)

    # P(epidemic | M intros, L quarantine) = 1 - (1-P)^(M-L)
    baseline = 1.0 - (1.0 - P)^M
    with_quarantine = 1.0 - (1.0 - P)^(M - L)
    reduction = baseline - with_quarantine

    per_quarantiner = L > 0 ? reduction / L : (M == 0 ? 0.0 : P * (1.0 - P)^(M - 1))

    # Marginal: benefit of the (L+1)-th person quarantining
    if L < M
        next = 1.0 - (1.0 - P)^(M - L - 1)
        marginal = with_quarantine - next
    else
        marginal = with_quarantine  # last non-quarantiner switches
    end

    return (; baseline, with_quarantine, reduction, per_quarantiner, marginal)
end

# ═══════════════════════════════════════════════════════════════════════════
# Communal isolation analysis
# ═══════════════════════════════════════════════════════════════════════════

"""
    isolation_benefit(Rc, c) -> NamedTuple

Compute the benefit of a fraction `c` of infected individuals isolating
(perfectly) during an established epidemic. Isolation reduces the effective
reproduction number to Rc′ = Rc(1−c).

Returns:
  - `effective_Rc` — Rc(1−c)
  - `baseline_attack_rate` — A(Rc) (no isolation)
  - `attack_rate_with_isolation` — A(Rc′)
  - `total_averted_fraction` — A(Rc) − A(Rc′)
  - `fraction_isolating` — c × A(Rc′) (fraction of population that isolates)
  - `per_isolator` — averted / fraction_isolating (benefit per isolating individual)
  - `marginal` — benefit of one more (infinitesimal) increase in c
"""
function isolation_benefit(Rc::Real, c::Real)
    Rc = Float64(Rc)
    c = Float64(c)
    0.0 <= c <= 1.0 || throw(ArgumentError("c must be in [0, 1]"))

    Rc_eff = Rc * (1.0 - c)
    A_base = attack_rate(Rc)
    A_c = attack_rate(Rc_eff)

    total_averted = A_base - A_c
    frac_isolating = c * A_c
    per_isolator = frac_isolating > 0 ? total_averted / frac_isolating :
        averted_by_isolation(Rc)

    # Marginal benefit: dA/dc via the effective Rc
    # If Rc_eff > 1: marginal = Rc * (1-A_c) / (1 - Rc_eff * (1-A_c))
    if Rc_eff > 1.0
        R_inf_c = Rc_eff * (1.0 - A_c)
        marginal = Rc * (1.0 - A_c) / (1.0 - R_inf_c)
    elseif Rc_eff == 1.0
        marginal = Inf
    else
        marginal = 0.0  # no epidemic to avert
    end

    return (;
        effective_Rc = Rc_eff, baseline_attack_rate = A_base,
        attack_rate_with_isolation = A_c, total_averted_fraction = total_averted,
        fraction_isolating = frac_isolating, per_isolator, marginal,
    )
end

# ═══════════════════════════════════════════════════════════════════════════
# Communal vaccination analysis
# ═══════════════════════════════════════════════════════════════════════════

"""
    vaccination_benefit(Rc, v) -> NamedTuple

Compute the benefit of a fraction `v` of the population being vaccinated
(perfectly) before the epidemic. Vaccination removes susceptibles, modifying
the final size among the unvaccinated.

The unvaccinated attack rate satisfies:
    A_u = 1 − exp(−Rc × (1−v) × A_u)
(i.e., effective Rc for unvaccinated = Rc(1−v)).

Total infections = (1−v) × A_u.

Returns:
  - `effective_Rc` — Rc(1−v) (the effective Rc among unvaccinated)
  - `baseline_attack_rate` — A(Rc) (no vaccination)
  - `unvax_attack_rate` — A_u (attack rate among unvaccinated)
  - `total_infected_fraction` — (1−v) × A_u
  - `total_averted_fraction` — A(Rc) − (1−v)×A_u
  - `per_vaccinee` — total_averted / v
  - `marginal_total` — marginal infections averted per additional vaccinee
  - `marginal_direct` — marginal direct benefit (probability vaccine prevents own infection)
  - `marginal_indirect` — marginal indirect benefit (averted descendant infections)
"""
function vaccination_benefit(Rc::Real, v::Real)
    Rc = Float64(Rc)
    v = Float64(v)
    0.0 <= v <= 1.0 || throw(ArgumentError("v must be in [0, 1]"))

    A_base = attack_rate(Rc)
    Rc_eff = Rc * (1.0 - v)
    A_u = attack_rate(Rc_eff)
    total_infected = (1.0 - v) * A_u
    total_averted = A_base - total_infected

    per_vaccinee = v > 0 ? total_averted / v : averted_by_vaccination(Rc).total

    # Marginal analysis
    marginal_direct = A_u  # probability next vaccinee would have been infected
    if Rc_eff > 1.0
        R_inf_eff = Rc_eff * (1.0 - A_u)
        F_eff = R_inf_eff / (1.0 - R_inf_eff)
        marginal_indirect = marginal_direct * F_eff
    elseif Rc_eff == 1.0
        marginal_indirect = Inf
    else
        marginal_indirect = 0.0
    end
    marginal_total = marginal_direct + marginal_indirect

    return (;
        effective_Rc = Rc_eff, baseline_attack_rate = A_base,
        unvax_attack_rate = A_u, total_infected_fraction = total_infected,
        total_averted_fraction = total_averted, per_vaccinee,
        marginal_total, marginal_direct, marginal_indirect,
    )
end

# ═══════════════════════════════════════════════════════════════════════════
# Distribution of averted infections (PGF recursion + Fourier inversion)
# ═══════════════════════════════════════════════════════════════════════════

"""
    averted_distribution(d::OffspringDistribution; maxsize=200, M=1024)

Compute the probability distribution of the number of infections averted
by a single individual isolating, using PGF recursion and discrete Fourier
inversion.

The generating function Ω(z) satisfies the recursion:
    Ω₀(z) = z
    Ωₙ₊₁(z) = z × μ(1 − pₛ + pₛ Ωₙ(z))
where pₛ is the "saved" probability (1 − extinction probability) and
μ is the offspring PGF.

Returns a vector `P` of length `maxsize` where `P[s+1]` is the probability
of averting exactly `s` infections (0-indexed: P[1] = P(0 averted)).
"""
function averted_distribution(d::OffspringDistribution; maxsize::Int = 200, M::Int = 1024)
    Rc = mean_Rc(d)
    Rc <= 0.0 && return [1.0; zeros(maxsize - 1)]

    # For Rc ≤ 1: no overdetermination; use unconditional total progeny GF (escape prob = 1)
    # For Rc > 1: an offspring infection is averted iff the individual would otherwise escape
    # the large epidemic, which occurs with probability p_escape = 1 - A(Rc) (equal to the
    # extinction probability q for Poisson offspring), giving subcritical mean R∞ = Rc * (1 - A) < 1.
    if Rc <= 1.0
        psuc = 1.0  # all descendants count as "averted"
    else
        psuc = 1.0 - attack_rate(Rc)
    end

    # Fourier inversion: evaluate Ω on M-th roots of unity scaled by r.
    # Choose an adaptive radius r = exp(-2 / max(maxsize, 20)) so r^-(s+1) <= e^2 ≈ 7.4
    # across the entire tail (preventing catastrophic roundoff amplification at large s).
    M > maxsize || throw(ArgumentError("FFT grid M=$M must exceed maxsize=$maxsize"))
    r = clamp(exp(-2.0 / max(maxsize, 20)), 0.5, 0.995)
    probs = zeros(Float64, maxsize)

    z_vals = [r * exp(2π * im * m / M) for m in 0:(M - 1)]
    omega_vals = copy(z_vals)

    # PGF recursion: iterate until convergence
    for _ in 1:max(maxsize + 100, 300)
        omega_new = [
            z * pgf(d, 1.0 - psuc + psuc * omega_vals[j])
                for (j, z) in enumerate(z_vals)
        ]
        maxdiff = maximum(abs.(omega_new .- omega_vals))
        omega_vals = omega_new
        maxdiff < 1.0e-12 && break
    end

    # Extract coefficients of z^{s+1} (shifted: "s averted" = tree size s+1)
    for s in 0:(maxsize - 1)
        coeff = 0.0 + 0.0im
        for m in 0:(M - 1)
            coeff += omega_vals[m + 1] * exp(-2π * im * m * (s + 1) / M)
        end
        probs[s + 1] = real(coeff) / (M * r^(s + 1))
    end

    # Clamp small negatives from numerical noise
    probs .= max.(probs, 0.0)

    return probs
end

# ═══════════════════════════════════════════════════════════════════════════
# Compliance game: game-theoretic framing
# ═══════════════════════════════════════════════════════════════════════════

"""
    ComplianceGame{I<:Intervention}

A public-goods game where individuals choose whether to comply with an
intervention. The compliance cost is borne by the individual; the benefit
depends on the aggregate compliance level (mean-field coupling).

Fields:
  - `intervention` — the type of intervention (Quarantine, Isolation, Vaccination)
  - `Rc` — baseline reproduction number (before any compliance)
  - `compliance_cost` — cost per individual of complying (in units of infections)
  - `infection_cost` — cost of one infection (default 1.0; for comparing with compliance_cost)
  - `offspring` — offspring distribution (for epidemic probability calculations)
"""
struct ComplianceGame{I <: Intervention, D <: OffspringDistribution}
    intervention::I
    Rc::Float64
    compliance_cost::Float64
    infection_cost::Float64
    offspring::D
end

function ComplianceGame(
        intervention::I, Rc::Real;
        compliance_cost::Real = 0.1,
        infection_cost::Real = 1.0,
        offspring::D = PoissonOffspring(Rc)
    ) where {
        I <: Intervention,
        D <: OffspringDistribution,
    }
    return ComplianceGame{I, D}(
        intervention, Float64(Rc), Float64(compliance_cost),
        Float64(infection_cost), offspring
    )
end

"""
    nash_compliance(game::ComplianceGame) -> Float64

Compute the Nash equilibrium compliance level.

- **Isolation**: Nash = 0 (no private benefit from isolation; rational
  agents never isolate voluntarily unless `compliance_cost ≤ 0`).
- **Vaccination**: Nash c* where marginal private benefit = compliance_cost.
  Private benefit = A(Rc_eff), the probability of averting own infection.
- **Quarantine**: not applicable as a continuous compliance game.

Returns the equilibrium compliance fraction ∈ [0, 1].
"""
function nash_compliance(game::ComplianceGame{Isolation})
    # Isolating has no private benefit — rational agents never isolate
    return game.compliance_cost <= 0.0 ? 1.0 : 0.0
end

function nash_compliance(game::ComplianceGame{Vaccination})
    Rc = game.Rc
    cost = game.compliance_cost / game.infection_cost
    Rc <= 1.0 && return 0.0

    # Nash: vaccinate while marginal private benefit > cost
    # Private benefit at compliance v: A(Rc(1-v)) = probability of averting own infection
    # Nash is where A(Rc(1-v)) = cost
    # Binary search for v* where A(Rc(1-v*)) = cost
    A_0 = attack_rate(Rc)
    A_0 <= cost && return 0.0  # even at v=0, private benefit < cost

    lo, hi = 0.0, 1.0
    for _ in 1:100
        mid = (lo + hi) / 2
        A_mid = attack_rate(Rc * (1.0 - mid))
        if A_mid > cost
            lo = mid
        else
            hi = mid
        end
    end
    return (lo + hi) / 2
end

function nash_compliance(game::ComplianceGame{Quarantine})
    # Quarantine is a discrete/threshold problem; return 0 for simplicity
    # (single quarantiner has negligible benefit unless compliance is already very high)
    return game.compliance_cost <= 0.0 ? 1.0 : 0.0
end

"""
    social_compliance(game::ComplianceGame) -> Float64

Compute the socially optimal compliance level where
marginal social benefit = compliance cost.

Social benefit includes both private and external effects.
"""
function _minimize_1d_grid_golden(f, lo::Float64, hi::Float64; n_grid::Int = 200)
    hi <= lo && return lo
    xs = range(lo, hi; length = n_grid + 1)
    best_x = lo
    best_val = f(lo)
    best_i = 1
    vals = Vector{Float64}(undef, length(xs))
    for (i, x) in enumerate(xs)
        v = f(x)
        vals[i] = v
        if v < best_val
            best_val = v
            best_x = x
            best_i = i
        end
    end
    # Refine locally around the best grid point via golden-section search
    a = best_i > 1 ? xs[best_i - 1] : lo
    b = best_i < length(xs) ? xs[best_i + 1] : hi
    φ = (sqrt(5.0) - 1.0) / 2.0
    c = b - φ * (b - a)
    d = a + φ * (b - a)
    fc, fd = f(c), f(d)
    for _ in 1:60
        if fc < fd
            b, d, fd = d, c, fc
            c = b - φ * (b - a)
            fc = f(c)
        else
            a, c, fc = c, d, fd
            d = a + φ * (b - a)
            fd = f(d)
        end
    end
    cand = (a + b) / 2
    fcand = f(cand)
    return fcand < best_val ? cand : best_x
end

function social_compliance(game::ComplianceGame{Isolation})
    Rc = game.Rc
    Rc <= 1.0 && return 0.0
    c_threshold = 1.0 - 1.0 / Rc
    # Exact global minimization of social cost A(Rc*(1-c)) * (c_inf + c * c_comp) over [0, c_threshold]
    cost_fn(c) = begin
        ar = isolation_benefit(Rc, c).attack_rate_with_isolation
        ar * game.infection_cost + c * ar * game.compliance_cost
    end
    best = _minimize_1d_grid_golden(cost_fn, 0.0, c_threshold)
    # Explicitly compare endpoints 0.0 and c_threshold (where attack rate vanishes)
    c0, ct, cb = cost_fn(0.0), cost_fn(c_threshold), cost_fn(best)
    if ct <= cb && ct <= c0
        return c_threshold
    elseif c0 <= cb
        return 0.0
    else
        return best
    end
end

function social_compliance(game::ComplianceGame{Vaccination})
    Rc = game.Rc
    Rc <= 1.0 && return 0.0
    v_threshold = 1.0 - 1.0 / Rc
    # Exact global minimization of social cost (1-v)*A(Rc*(1-v))*c_inf + v*c_comp over [0, v_threshold]
    cost_fn(v) = begin
        inf = vaccination_benefit(Rc, v).total_infected_fraction
        inf * game.infection_cost + v * game.compliance_cost
    end
    best = _minimize_1d_grid_golden(cost_fn, 0.0, v_threshold)
    c0, ct, cb = cost_fn(0.0), cost_fn(v_threshold), cost_fn(best)
    if c0 <= cb && c0 <= ct
        return 0.0
    elseif ct <= cb
        return v_threshold
    else
        return best
    end
end

function social_compliance(game::ComplianceGame{Quarantine})
    game.Rc <= 1.0 && return 0.0
    return game.compliance_cost <= game.infection_cost * attack_rate(game.Rc) ? 1.0 : 0.0
end

"""
    compliance_welfare(game::ComplianceGame) -> NamedTuple

Compute welfare metrics for the compliance game:
  - `nash` — Nash equilibrium compliance
  - `social` — Social optimum compliance
  - `nash_attack_rate` — attack rate at Nash
  - `social_attack_rate` — attack rate at social optimum
  - `nash_cost` — total social cost at Nash (infections + compliance)
  - `social_cost` — total social cost at social optimum
  - `price_of_anarchy` — nash_cost / social_cost
  - `externality_ratio` — fraction of benefit that is external at Nash
"""
function compliance_welfare(game::ComplianceGame)
    cn = nash_compliance(game)
    cs = social_compliance(game)

    function total_cost(c)
        if game.intervention isa Vaccination
            b = vaccination_benefit(game.Rc, c)
            infected = b.total_infected_fraction
        elseif game.intervention isa Isolation
            b = isolation_benefit(game.Rc, c)
            infected = b.attack_rate_with_isolation
            # fraction isolating bears cost
        else
            infected = attack_rate(game.Rc)
        end

        if game.intervention isa Vaccination
            compliance_burden = c * game.compliance_cost
            return infected * game.infection_cost + compliance_burden
        elseif game.intervention isa Isolation
            frac_isolating = c * b.attack_rate_with_isolation
            compliance_burden = frac_isolating * game.compliance_cost
            return infected * game.infection_cost + compliance_burden
        else
            return infected * game.infection_cost
        end
    end

    nash_cost = total_cost(cn)
    social_cost = total_cost(cs)
    poa = social_cost > 0 ? nash_cost / social_cost : 1.0

    # Externality ratio at Nash
    if game.intervention isa Vaccination && cn > 0
        b = vaccination_benefit(game.Rc, cn)
        ext = b.marginal_indirect / b.marginal_total
    elseif game.intervention isa Isolation
        ext = 1.0  # isolation has no private benefit
    else
        ext = 1.0
    end

    nash_ar = if game.intervention isa Vaccination
        vaccination_benefit(game.Rc, cn).total_infected_fraction
    elseif game.intervention isa Isolation
        isolation_benefit(game.Rc, cn).attack_rate_with_isolation
    else
        (1.0 - cn) * attack_rate(game.Rc)
    end
    social_ar = if game.intervention isa Vaccination
        vaccination_benefit(game.Rc, cs).total_infected_fraction
    elseif game.intervention isa Isolation
        isolation_benefit(game.Rc, cs).attack_rate_with_isolation
    else
        (1.0 - cs) * attack_rate(game.Rc)
    end

    return (;
        nash = cn, social = cs,
        nash_attack_rate = nash_ar, social_attack_rate = social_ar,
        nash_cost, social_cost,
        price_of_anarchy = poa, externality_ratio = ext,
    )
end
