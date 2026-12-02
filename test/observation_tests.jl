@testset "Bridge 6 — reporting / observation channels" begin
    # Under-ascertainment scales reported prevalence; S, R untouched.
    ch = reporting_channel(; ascertainment = 0.4)
    m = [0.7, 0.2, 0.1]
    @test report_observation(ch, m) ≈ [0.7, 0.08, 0.1]

    # Channels COMPOSE as lenses: ascertainments multiply.
    ch2 = compose_seq(
        reporting_channel(; ascertainment = 0.4),
        reporting_channel(; ascertainment = 0.5)
    )
    @test report_observation(ch2, m) ≈ [0.7, 0.2 * 0.4 * 0.5, 0.1]

    # Composing with the identity (perfect) channel is a no-op.
    perfect = reporting_channel(; ascertainment = 1.0)
    @test report_observation(compose_seq(ch, perfect), m) ≈ report_observation(ch, m)
    @test report_observation(perfect, m) ≈ m

    # Belief update is a convex combination: posterior lies between prior and report.
    prior = [0.7, 0.3, 0.0]
    obs = [0.6, 0.4, 0.0]
    post = update_game_belief(prior, obs; gain = 0.25)
    @test post ≈ 0.75 .* prior .+ 0.25 .* obs
    @test all(min.(prior, obs) .- 1.0e-12 .<= post .<= max.(prior, obs) .+ 1.0e-12)

    # observed_mfg: under perfect observation it reproduces the un-observed solution.
    prob = sir_npi_nash(; T = 30.0, Δt = 0.5)
    base = solve_nash_mfg(prob; maxiter = 200, tol = 1.0e-6)
    obs_perfect = solve_nash_mfg(
        observed_mfg(prob, reporting_channel(; ascertainment = 1.0));
        maxiter = 200, tol = 1.0e-6
    )
    @test obs_perfect.converged
    @test obs_perfect.cost ≈ base.cost atol = 1.0e-6

    # Under-ascertainment changes behaviour: agents see less infection, so distance
    # less => a higher epidemic peak than under perfect observation.
    obs_under = solve_nash_mfg(
        observed_mfg(prob, reporting_channel(; ascertainment = 0.3));
        maxiter = 200, tol = 1.0e-6
    )
    @test obs_under.converged
    peak(sol) = maximum(mt[2] for mt in sol.m_traj)
    @test peak(obs_under) > peak(base) - 1.0e-9
end
