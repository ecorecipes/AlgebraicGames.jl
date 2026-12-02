@testset "Strategic Vaccination & Socialization MFG (Liu & Dayanıklı 2026)" begin
    @testset "Analytical structure (Theorem 2.2 / eq. 10)" begin
        m = strategic_vaccination_datainformed()
        T, Δt = 80.0, 0.016
        sol = solve_strategic_vaccination(m; T = T, Δt = Δt, maxiter = 500, damping = 0.5)
        @test sol.converged

        # Conservation of the probability simplex S + I + R = 1 (every group, time).
        @test maximum(
            abs(sum(sol.p[t][k, :]) - 1.0)
                for t in eachindex(sol.p), k in 1:(m.K)
        ) < 1.0e-10

        # Closed-form value functions: u(I) = (c_I/γ)(1 - e^{-γ(T-t)}), u(R) = 0.
        for (ti, t) in enumerate(sol.ts), k in 1:(m.K)
            cf = (m.c_I[k] / m.γ[k]) * (1 - exp(-m.γ[k] * (T - t)))
            @test sol.u[ti][k, 2] ≈ cf atol = 1.0e-12
            @test sol.u[ti][k, 3] == 0.0
        end

        # Density stays in the simplex (nonnegativity).
        @test all(all(sol.p[t][k, :] .>= -1.0e-9) for t in eachindex(sol.p), k in 1:(m.K))
    end

    @testset "At-most-one-jump bang-bang vaccination (Theorem 2.5)" begin
        # Single population: the equilibrium vaccination rate has at most one jump,
        # occurring exactly where κ·u_t(S) = c_ν.
        c_ν, κ = 0.01, 0.05
        s = strategic_vaccination_single(; c_ν = c_ν, κ = κ, β = 0.4, γ = 1 / 7, c_I = 1.0, λS = 0.9)
        sol = solve_strategic_vaccination(s; T = 80.0, Δt = 0.05, damping = 0.5)
        @test sol.converged
        @test sv_count_jumps(sol, 1) == 1                 # at most one jump
        @test sol.ν[1][1] == 1.0                          # starts vaccinating
        @test sol.ν[end][1] == 0.0                        # stops by the horizon

        # Threshold characterization: at the jump time, κ·u(S) ≈ c_ν = κ·(c_ν/κ).
        jt = sv_jump_time(sol, 1)
        ji = findfirst(t -> sol.ts[t] >= jt, eachindex(sol.ts))
        @test κ * sol.u[ji][1, 1] ≈ c_ν atol = 2.0e-3

        # Each group of the data-informed model also has at most one jump.
        m = strategic_vaccination_datainformed()
        msol = solve_strategic_vaccination(m; T = 80.0, Δt = 0.016, damping = 0.5)
        @test all(sv_count_jumps(msol, k) <= 1 for k in 1:(m.K))
    end

    @testset "Multi-population qualitative findings (paper §4.2)" begin
        m = strategic_vaccination_datainformed()
        sol = solve_strategic_vaccination(m; T = 80.0, Δt = 0.016, maxiter = 500, damping = 0.5)
        @test sol.converged

        peakI = [maximum(sol.p[t][k, 2] for t in eachindex(sol.p)) for k in 1:3]
        jumps = [sv_jump_time(sol, k) for k in 1:3]
        minα = [minimum(sol.αS[t][k] for t in eachindex(sol.αS)) for k in 1:3]

        # Infection proportion is highest in low-income, then middle, then high.
        @test peakI[1] > peakI[2] > peakI[3]

        # Low-income vaccinate for a shorter period (earlier jump) than high-income.
        @test jumps[1] < jumps[2] < jumps[3]

        # Lower-income groups choose lower (minimum) socialization levels.
        @test minα[1] < minα[2] < minα[3]

        # All groups socialize below their guideline at some point (precaution).
        @test all(minα[k] < m.λS[k] for k in 1:3)
    end

    @testset "Categorical game-net representation + lowering" begin
        m = strategic_vaccination_datainformed()
        g = strategic_vaccination_game(m; group = 1)

        # The higher-level representation is a CostGameNet with the model's
        # players, decisions and control links.
        @test game_players(g.net) == [:individual]
        @test AlgebraicGames.all_decisions(g.net) == [:socialization, :vaccination]

        # It lowers, via the schema→OpenGame functor, to two decision nodes.
        og = to_open_game(g.net)
        @test og.players == ["socialization", "vaccination"]

        # Lowering functor recovers the executable FBODE model.
        @test to_strategic_vaccination_mfg(g) === m

        # Consistency: the schema-generated vector field equals the solver's
        # forward density dynamics at arbitrary (p, [α, ν]) — the categorical and
        # lowered representations agree.
        vf = strategic_vaccination_forward(g)
        k = 1
        β, κ, γ, λI, w, mk = m.β[k], m.κ[k], m.γ[k], m.λI[k], m.w[k, k], m.m[k]
        for (pS, pI, pR, α, ν) in [
                (0.9, 0.08, 0.02, 0.85, 1.0),
                (0.5, 0.2, 0.3, 0.83, 0.0),
                (0.7, 0.15, 0.15, 0.9, 1.0),
            ]
            dm = vf([pS, pI, pR], [α, ν], 1)
            Z = w * λI * pI * mk
            inf = β * α * Z * pS
            vac = κ * ν * pS
            rec = γ * pI
            @test dm ≈ [-inf - vac, inf - rec, rec + vac] atol = 1.0e-12
        end

        # Companion model (waning): the schema gains an R→S transition and its
        # vector field matches the solver's forward dynamics including +η·p(R).
        mi = strategic_vaccination_incorp()
        gi = strategic_vaccination_game(mi; group = 1)          # a follower group, η>0
        @test :waning in [t.name for t in gi.net.dynamics.transitions]
        vfi = strategic_vaccination_forward(gi)
        k = 1
        β, κ, γ, λI, w, mk, η = mi.β[k], mi.κ[k], mi.γ[k], mi.λI[k], mi.w[k, k], mi.m[k],
            mi.η[k]
        pS, pI, pR, α, ν = 0.7, 0.12, 0.18, 0.85, 0.04
        dm = vfi([pS, pI, pR], [α, ν], 1)
        Z = w * λI * pI * mk
        inf = β * α * Z * pS
        vac = κ * ν * pS
        rec = γ * pI
        wan = η * pR
        @test dm ≈ [-inf - vac + wan, inf - rec, rec + vac - wan] atol = 1.0e-12
    end

    @testset "Awareness lengthens vaccination (population-awareness, §3)" begin
        # The paper shows stricter distancing on the infected (lower λ^I) suppresses
        # the outbreak. Here we check a monotone comparative-statics direction that
        # the FBODE captures: a higher infected-socialization guideline λ^I raises the
        # infection pressure Z and the peak prevalence.
        m_lo = strategic_vaccination_datainformed(; λI = 0.6)
        m_hi = strategic_vaccination_datainformed(; λI = 0.9)
        s_lo = solve_strategic_vaccination(m_lo; T = 80.0, Δt = 0.016, damping = 0.5)
        s_hi = solve_strategic_vaccination(m_hi; T = 80.0, Δt = 0.016, damping = 0.5)
        peak_lo = maximum(s_lo.p[t][1, 2] for t in eachindex(s_lo.p))
        peak_hi = maximum(s_hi.p[t][1, 2] for t in eachindex(s_hi.p))
        @test peak_hi > peak_lo
    end

    @testset "Reference-code regression (huaningliu/BangBangEpidemicMFG)" begin
        # Quantitative match to the authors' reference Python solver (original.py,
        # BangBangEXP.ipynb). Tolerances absorb explicit-Euler vs scipy RK45.
        #
        # Single population (notebook cell 2): β=0.4, γ=1/7, κ=0.005, c_ν=0.001,
        # c_I=c_λ=1, λ=0.9, T=80, Nt=5000. Reference output:
        #   t*=63.501, u0(S)=4.7646, peak u(S)=4.8342, peak p(I)=0.14146, min α=0.8092.
        Δt = 80.0 / 4999
        s = strategic_vaccination_single()      # defaults == the reference experiment
        sol = solve_strategic_vaccination(s; T = 80.0, Δt = Δt, maxiter = 2000, damping = 0.5)
        uS = [sol.u[t][1, 1] for t in eachindex(sol.u)]
        pI = [sol.p[t][1, 2] for t in eachindex(sol.p)]
        @test sv_jump_time(sol, 1) ≈ 63.5 atol = 0.3
        @test uS[1] ≈ 4.7646 atol = 0.01            # u_0(S)
        @test maximum(uS) ≈ 4.8342 atol = 0.01      # peak value
        @test maximum(pI) ≈ 0.14146 atol = 1.0e-3     # peak prevalence
        @test minimum(sol.αS[t][1] for t in eachindex(sol.αS)) ≈ 0.8092 atol = 2.0e-3

        # Multi-population (Table 2). Reference per-group jump time / peak p(I):
        #   g1: 16.05, 0.11353   g2: 18.32, 0.10355   g3: 22.57, 0.09390.
        m = strategic_vaccination_datainformed()
        msol = solve_strategic_vaccination(m; T = 80.0, Δt = 0.016, maxiter = 2000, damping = 0.5)
        ref_t = (16.05, 18.32, 22.57)
        ref_pk = (0.11353, 0.10355, 0.0939)
        for k in 1:3
            @test sv_jump_time(msol, k) ≈ ref_t[k] atol = 0.3
            @test maximum(msol.p[t][k, 2] for t in eachindex(msol.p)) ≈ ref_pk[k] atol = 2.0e-3
        end
    end

    @testset "Companion model: quadratic cost + waning (arXiv:2512.23188)" begin
        # Six-group survey-calibrated experiment with QUADRATIC vaccination cost
        # (smooth interior ν), WANING immunity (η>0), and follower/indifferent types.
        m = strategic_vaccination_incorp()
        @test m.vacc_cost == :quadratic
        @test m.follower == [true, true, true, false, false, false]
        Δt = 100.0 / 9999
        sol = solve_strategic_vaccination(
            m; T = 100.0, Δt = Δt, maxiter = 2000, tol = 1.0e-7,
            damping = 0.5
        )
        @test sol.converged

        # Conservation across all groups.
        @test maximum(
            abs(sum(sol.p[t][k, :]) - 1.0)
                for t in eachindex(sol.p), k in 1:6
        ) < 1.0e-10

        # Waning ⇒ u(R) is no longer identically zero and is nonnegative.
        @test maximum(abs(sol.u[t][k, 3]) for t in eachindex(sol.u), k in 1:6) > 1.0e-3
        @test all(sol.u[t][k, 3] >= -1.0e-9 for t in eachindex(sol.u), k in 1:6)

        # Vaccination is smooth/interior (no bang-bang jump) and matches the FOC
        # ν = clamp(κ(u(S)-u(R))/(2c_ν), 0, V).
        for k in 1:6
            @test sv_count_jumps(sol, k) == 0
            t = 50
            uS, uR = sol.u[t][k, 1], sol.u[t][k, 3]
            foc = clamp(m.κ[k] * (uS - uR) / (2 * m.c_ν[k]), 0.0, m.V)
            @test sol.ν[t][k] ≈ foc atol = 1.0e-9
        end

        # Behavioral targets: followers (1:3) approach guideline λ^S; indifferents
        # (4:6) approach maximal socialization 1.
        for k in 1:3
            @test maximum(sol.αS[t][k] for t in eachindex(sol.αS)) ≈ m.λS[k] atol = 1.0e-3
        end
        for k in 4:6
            @test maximum(sol.αS[t][k] for t in eachindex(sol.αS)) ≈ 1.0 atol = 1.0e-3
        end

        # Free-rider finding: within each income level the authority-indifferent
        # group (socializing more) has a higher infection peak than the follower.
        peak(k) = maximum(sol.p[t][k, 2] for t in eachindex(sol.p))
        @test peak(4) > peak(1)   # LI > LF
        @test peak(5) > peak(2)   # MI > MF
        @test peak(6) > peak(3)   # HI > HF

        # Reference-code regression (huaningliu/incorpMFGNumerical, mfg_soc_vaxx.ipynb):
        ref_peak = (0.11985, 0.101, 0.0826, 0.13002, 0.1198, 0.10917)
        ref_nu0 = (0.05087, 0.04953, 0.04996, 0.04705, 0.04818, 0.05)
        for k in 1:6
            @test peak(k) ≈ ref_peak[k] atol = 1.0e-3
            @test sol.ν[1][k] ≈ ref_nu0[k] atol = 1.0e-3
        end
    end

    @testset "Graphon (⊗) composition + lowering" begin
        # The multi-population model = K-fold tensor product of per-group games
        # + graphon coupling (the K×K contact matrix as a wiring diagram).
        function check_graphon(model, T, Δt)
            K = model.K
            gg = strategic_vaccination_graphon(model)

            # The product net is the K-fold ⊗ over disjoint per-group states.
            @test AlgebraicGames.nstates(gg.product) == 3K
            snames = Set(gg.product.dynamics.states)
            for k in 1:K, s in (:S, :I, :R)
                @test Symbol(gg.labels[k], :_, s) in snames
            end

            sol = solve_strategic_vaccination(
                model; T = T, Δt = Δt, maxiter = 2000,
                tol = 1.0e-7, damping = 0.5
            )
            gfwd = graphon_forward(gg)

            # graphon pressure Zᵏ matches the definition.
            P = sol.p[100]
            Zref = [
                sum(
                    model.w[k, l] * AlgebraicGames._alphabar_I(model, l) *
                        P[l, 2] * model.m[l] for l in 1:K
                ) for k in 1:K
            ]
            @test graphon_pressure(gg, P) ≈ Zref atol = 1.0e-12

            # The graphon lowering reproduces the monolithic solver's forward step
            # (local product-net field + off-diagonal coupling), to machine precision.
            for t in (1, 10, 100, length(sol.ν) ÷ 2)
                Pflat = vec(permutedims(sol.p[t]))           # [g1_S,g1_I,g1_R,g2_S,…]
                uflat = Float64[]
                for k in 1:K
                    push!(uflat, sol.αS[t][k])
                    push!(uflat, sol.ν[t][k])
                end
                dP = gfwd(Pflat, uflat, t)
                solver_dP = vec(permutedims((sol.p[t + 1] .- sol.p[t]) ./ Δt))
                @test dP ≈ solver_dP atol = 1.0e-12
            end
        end

        check_graphon(strategic_vaccination_datainformed(), 80.0, 0.016)   # 3-group bang-bang
        check_graphon(strategic_vaccination_incorp(), 100.0, 100 / 9999)   # 6-group companion

        # tensor_game_nets generalizes the binary ⊗ with clean per-group labels.
        g = strategic_vaccination_game(strategic_vaccination_datainformed(); group = 1)
        prod3 = tensor_game_nets([g.net, g.net, g.net], [:a, :b, :c])
        @test AlgebraicGames.nstates(prod3) == 9
        @test :a_S in prod3.dynamics.states && :c_R in prod3.dynamics.states
    end
end
