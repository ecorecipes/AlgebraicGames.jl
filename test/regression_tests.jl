@testset "Open game regressions" begin
    g = simultaneous_game(["p1", "p2", "p3"],
                          [[:A, :B], [:A, :B], [:A, :B]],
                          (a, b, c) -> begin
                              same = a == b == c
                              same ? (1.0, 1.0, 1.0) : (0.0, 0.0, 0.0)
                          end)
    strategies = Dict("p1" => _ -> :A, "p2" => _ -> :A, "p3" => _ -> :A)
    diagnostics = check_equilibrium(g, strategies; state=(nothing, nothing, nothing))
    @test length(diagnostics) == 3
    @test all(d.is_equilibrium for d in diagnostics)

    empty_sim = simultaneous_game(String[], Any[], () -> ())
    @test isempty(check_equilibrium(empty_sim, Dict(); state=nothing))
    @test is_game_equilibrium(empty_sim, Dict(); state=nothing)

    empty_seq = sequential_game(; players=String[], action_spaces=Any[], payoffs=() -> ())
    @test isempty(check_equilibrium(empty_seq, Dict(); state=nothing))
    @test is_game_equilibrium(empty_seq, Dict(); state=nothing)
end

@testset "Categorical game regressions" begin
    g1 = nash_npi_game()
    g2 = nash_npi_game()

    gs = compose_games_sequential(g1, g2)
    @test [d.name for d in gs.dynamics.form.decisions] == [:distancing, :distancing_2]
    @test [(cl.decision, cl.transition) for cl in gs.dynamics.control_links] ==
          [(:distancing, :infection), (:distancing_2, :infection_2)]
    @test sort([(c.type, c.target) for c in gs.costs]) ==
          sort([(:linear_state, :I), (:quadratic_control, :distancing),
                (:linear_state, :I), (:quadratic_control, :distancing_2)])

    gp = compose_games_parallel(g1, g2)
    @test game_players(gp) == [:pop1_individual, :pop2_individual]
    @test AlgebraicGames.all_decisions(gp) == [:pop1_distancing, :pop2_distancing]
    @test [(cl.decision, cl.transition) for cl in gp.dynamics.control_links] ==
          [(:pop1_distancing, :pop1_infection), (:pop2_distancing, :pop2_infection)]
    @test length(gp.costs) == 4

    vf = generate_vectorfield(gp)
    dm = vf([0.99, 0.01, 0.0, 0.98, 0.02, 0.0], [0.1, 0.2], 1)
    @test dm ≈ [-0.004455, 0.001955, 0.0025, -0.00784, 0.00284, 0.005]

    running_cost = generate_running_cost(gp, :pop2_individual)
    @test running_cost([0.99, 0.01, 0.0, 0.98, 0.02, 0.0], [0.1, 0.2], 1) ≈ 0.06
end

@testset "Game net regressions" begin
    g = EpiGameNet([:S, :I, :R])
    add_transition!(g, :infection, 0.5, [:S, :I], [:I, :I])
    add_transition!(g, :recovery, 0.25, [:I], [:R])
    add_player!(g, :planner)
    add_control!(g, :u, :planner, :infection; lb=0.0, ub=1.0, modifier=:direct)
    add_control!(g, :u, :planner, :recovery; lb=0.0, ub=1.0, modifier=:direct)

    @test ncontrols(g) == 1
    @test length(player_controls(g, :planner)) == 1

    vf = generate_forward(g)
    @test vf([0.9, 0.1, 0.0], [0.2], 1) ≈ [-0.009, 0.004, 0.005]

    foc_game = EpiGameNet([:S, :I, :R])
    add_transition!(foc_game, :progression, 1.0, [:S], [:I])
    add_transition!(foc_game, :recovery, 1.0, [:I], [:R])
    add_transition!(foc_game, :relapse, 1.0, [:I], [:S])
    add_player!(foc_game, :planner)
    add_control!(foc_game, :u, :planner, :progression; lb=0.0, ub=1.0, modifier=:complement)
    add_control!(foc_game, :v, :planner, :progression; lb=0.0, ub=1.0, modifier=:complement)
    add_cost!(foc_game, :u_cost, :planner, :quadratic_control, :u, 2.0)
    add_cost!(foc_game, :v_cost, :planner, :quadratic_control, :v, 4.0)

    foc = AlgebraicGames.generate_nash_foc(foc_game, :planner, 1.0, 1.0)
    u_star = foc([1.0, 0.0, 0.0], [0.0, 1.0, 0.0], 1)
    @test u_star[1] ≈ 3 / 7 atol = 1e-8
    @test u_star[2] ≈ 1 / 7 atol = 1e-8

    stack_game = EpiGameNet([:S, :I, :R])
    add_transition!(stack_game, :infection, 0.5, [:S, :I], [:I, :I])
    add_transition!(stack_game, :recovery, 0.25, [:I], [:R])
    set_initial!(stack_game, :S, 0.99)
    set_initial!(stack_game, :I, 0.01)
    set_initial!(stack_game, :R, 0.0)
    add_player!(stack_game, :regulator)
    add_control!(stack_game, :lockdown, :regulator, :infection; lb=0.0, ub=0.5,
                 modifier=:complement)
    add_cost!(stack_game, :lockdown_cost, :regulator, :quadratic_control, :lockdown, 1.0)
    add_cost!(stack_game, :reg_infection, :regulator, :quadratic_state, :I, 5.0)
    add_player!(stack_game, :individual)
    add_control!(stack_game, :u, :individual, :infection; lb=0.0, ub=1.0,
                 modifier=:complement)
    add_cost!(stack_game, :infection_cost, :individual, :linear_state, :I, 1.0)
    add_cost!(stack_game, :distancing_cost, :individual, :quadratic_control, :u, 2.0)

    stack = to_stackelberg(stack_game; leader=:regulator, follower_player=:individual,
                           T=2.0, Δt=1.0)
    follower_prob = stack.make_follower([[0.1], [0.1]])
    follower_sol = solve_nash_mfg(follower_prob; maxiter=10, tol=1e-4)
    @test length(follower_sol.u_traj) == follower_prob.n_steps
    @test follower_sol.cost >= 0.0
    @test stack.leader_cost(follower_sol.m_traj, [[0.1], [0.1]]) >= 0.0
end

@testset "ACSet regressions" begin
    ga = SIRGameNet()
    add_player!(ga, :planner)
    add_game_decision!(ga, :v, :planner; lb=0.0, ub=1.0)
    add_control_link!(ga, :v, :infection; modifier=:direct)
    add_cost!(ga, :v_cost, :planner, :quadratic_control, :v, 2.0)

    vf_ac = acset_vectorfield(ga)
    rc_ac = acset_running_cost(ga, :planner)
    eg = to_epi_game_net(ga)
    vf_epi = generate_forward(eg)
    rc_epi = generate_cost(eg, :planner)
    m = [0.9, 0.1, 0.0]
    u = [0.2]
    @test vf_ac(m, u, 1) ≈ vf_epi(m, u, 1)
    @test rc_ac(m, u, 1) ≈ rc_epi(m, u, 1)

    gb = SIRGameNet()
    add_player!(gb, :planner)
    add_game_decision!(gb, :u, :planner; lb=0.0, ub=1.0)
    add_control_link!(gb, :u, :infection; modifier=:complement)
    add_control_link!(gb, :u, :recovery; modifier=:direct)
    eg2 = to_epi_game_net(gb)
    @test ncontrols(eg2) == 1
    vf_shared = generate_forward(eg2)
    @test vf_shared(m, [0.2], 1) ≈ [-0.036, 0.031, 0.005]

    prob = acset_to_mfg_problem(NashNPIGameNet(),
                                Dict{Symbol,Real}(:S => 0.99f0, :I => 0.01, :R => 0);
                                T=5.0,
                                Δt=1.0,
                                type=:nash,
                                player=:individual)
    @test prob.m0 ≈ [0.99, 0.01, 0.0]
    sol = solve_nash_mfg(prob; maxiter=20, tol=1e-3)
    @test length(sol.u_traj) == prob.n_steps
end

@testset "Mean field regressions" begin
    simple_prob = MFGProblem(1,
                             1.0,
                             [1.0],
                             [0.0],
                             (m, u, t) -> [0.0],
                             (m, J_next, u, t) -> [0.0],
                             (m, J_next, t) -> [0.0],
                             (m, u, t) -> 0.0,
                             (0.0, 1.0))
    stack = StackelbergMFG(_ -> simple_prob,
                           (m_traj, λ_traj) -> sum((λ[1] - 0.5)^2 for λ in λ_traj),
                           1,
                           (0.0, 1.0),
                           1,
                           1.0)

    res0 = solve_stackelberg_mfg(stack; maxiter=0, n_basis=1)
    @test !res0.converged
    @test res0.iterations == 0

    res1 = solve_stackelberg_mfg(stack; maxiter=1, tol=1e-12, lr=0.1, n_basis=1)
    @test !res1.converged
    @test res1.iterations == 1

    dummy(cost) = MFGSolution(Vector{Vector{Float64}}(), Vector{Vector{Float64}}(),
                              Vector{Vector{Float64}}(), cost, true, 1)
    @test_logs (:warn, r"PoA") begin
        metrics = welfare_metrics(; nash=dummy(1.0), social_optimum=dummy(0.0))
        @test isinf(metrics.PoA)
    end
end

@testset "Vaccination port regressions" begin
    switch_time(u_traj, Δt, v_max) = begin
        idx = findfirst(u -> u[1] < v_max / 2, u_traj)
        idx === nothing ? length(u_traj) * Δt : (idx - 1) * Δt
    end

    nash_prob = sir_vaccination_nash(; S0=0.4, I0=0.4, Δt=1e-4)
    nash_sol = solve_nash_mfg(nash_prob; maxiter=20, tol=1e-8, damping=1.0)
    @test nash_sol.converged
    @test nash_sol.iterations <= 4
    @test nash_sol.cost ≈ 0.6824920612041248 atol = 4e-5
    @test switch_time(nash_sol.u_traj, nash_prob.Δt, 10.0) ≈ 0.0247 atol = 1e-4

    so_prob = sir_vaccination_social_optimum(; S0=0.4, I0=0.4, Δt=1e-4)
    so_sol = solve_social_optimum(so_prob; maxiter=20, tol=1e-8, damping=1.0)
    @test so_sol.converged
    @test so_sol.iterations <= 6
    @test so_sol.cost ≈ 0.6818327585381363 atol = 1e-8
    @test switch_time(so_sol.u_traj, so_prob.Δt, 10.0) ≈ 0.0324 atol = 1e-4

    @test so_sol.cost < nash_sol.cost
end

@testset "Finite-N vaccination regressions" begin
    eq = sir_vaccination_finite_n_equilibrium(10; maxiter=200)
    @test eq.converged
    @test eq.policy[1, 5, 5] == 10.0
    @test eq.policy[1, 10, 4] == 0.0
    @test eq.susceptible_values[1, 5, 5] ≈ 0.641534695593339 atol = 1e-12
    @test eq.infected_values[1, 5, 5] ≈ 1.0 atol = 1e-12

    opt = sir_vaccination_finite_n_social_optimum(10)
    @test opt.policy[1, 5, 5] == 10.0
    @test opt.values[1, 5, 5] ≈ 0.6445194344927112 atol = 1e-12
    @test opt.values[1, 5, 5] > eq.susceptible_values[1, 5, 5]
end

@testset "Stackelberg epidemic port regressions" begin
    @test_throws ArgumentError sir_contact_stackelberg(β_reg=(0.2,), λ_goal=(1.0, 0.7))
    @test_throws ArgumentError seird_contact_stackelberg(β_reg=(0.2, 0.2),
                                                         λ_goal=(1.0, 1.0, 0.7))

    sir_stack = sir_contact_stackelberg(; T=2.0, Δt=0.5)
    sir_λ = [[1.0, 0.7] for _ in 1:(sir_stack.n_steps)]
    sir_prob = sir_stack.make_follower(sir_λ)
    sir_sol = solve_nash_mfg(sir_prob; maxiter=50, tol=1e-6)
    @test sir_sol.converged
    @test length(sir_sol.u_traj) == sir_prob.n_steps
    @test all(u -> 0.0 <= u[1] <= 1.0, sir_sol.u_traj)
    @test all(m -> isapprox(sum(m), 1.0; atol=1e-10), sir_sol.m_traj)

    sir_leader = solve_stackelberg_mfg(sir_stack; maxiter=1, lr=0.05, n_basis=2)
    @test length(sir_leader.λ_traj) == sir_stack.n_steps
    @test length(sir_leader.λ_traj[1]) == 2
    @test sir_leader.leader_cost >= 0.0

    seird_stack = seird_contact_stackelberg(; T=2.0, Δt=0.5)
    seird_λ = [[1.0, 1.0, 0.7] for _ in 1:(seird_stack.n_steps)]
    seird_prob = seird_stack.make_follower(seird_λ)
    seird_sol = solve_nash_mfg(seird_prob; maxiter=50, tol=1e-6)
    @test seird_sol.converged
    @test length(seird_sol.u_traj) == seird_prob.n_steps
    @test all(u -> 0.0 <= u[1] <= 1.0, seird_sol.u_traj)
    @test all(m -> isapprox(sum(m), 1.0; atol=1e-10), seird_sol.m_traj)
    @test seird_sol.m_traj[end][4] >= seird_sol.m_traj[1][4]

    seird_leader = solve_stackelberg_mfg(seird_stack; maxiter=1, lr=0.05, n_basis=2)
    @test length(seird_leader.λ_traj) == seird_stack.n_steps
    @test length(seird_leader.λ_traj[1]) == 3
    @test seird_leader.leader_cost >= 0.0
end

@testset "Generic generators reproduce hand-coded SIR solvers" begin
    # The schema-driven Nash/SO generators must reproduce the hand-derived,
    # Pontryagin-validated `sir_npi_nash` / `sir_npi_social_optimum`.
    β, γ, c_I, c_u = 0.5, 0.25, 1.0, 2.0
    T, Δt = 50.0, 0.5

    g = EpiGameNet([:S, :I, :R])
    add_transition!(g, :infection, β, [:S, :I], [:I, :I])
    add_transition!(g, :recovery, γ, [:I], [:R])
    add_player!(g, :individual)
    add_control!(g, :u, :individual, :infection; lb=0.0, ub=1.0, modifier=:complement)
    add_cost!(g, :inf, :individual, :linear_state, :I, c_I)
    add_cost!(g, :dist, :individual, :quadratic_control, :u, c_u)
    set_initial!(g, :S, 0.99)
    set_initial!(g, :I, 0.01)
    set_initial!(g, :R, 0.0)

    # --- SO FOC formula matches exactly (no analytical-J shortcut on either side) ---
    so_foc = AlgebraicGames.generate_so_foc(g, T, Δt)
    so_prob = sir_npi_social_optimum(; β=β, γ=γ, c_I=c_I, c_u=c_u, T=T, Δt=Δt)
    for (m, t) in [([0.9, 0.1, 0.0], 1), ([0.7, 0.2, 0.1], 10), ([0.5, 0.05, 0.45], 50)]
        λ_next = [0.1, 0.6, 0.0]   # interior (unclamped) control
        @test so_foc(m, λ_next, t) ≈ so_prob.optimal_control(m, λ_next, t) atol = 1e-10
    end

    # --- Full-solve agreement (the meaningful end-to-end check) ---
    # Nash: the generic backward computes J_I numerically (driver c_I - γ·J_I),
    # which equals the hand-coded analytical J_I up to Euler error → tiny gap.
    gp = to_mfg_problem(g; T=T, Δt=Δt, type=:nash, player=:individual)
    gsol = solve_nash_mfg(gp; maxiter=300, tol=1e-8)
    hp = sir_npi_nash(; β=β, γ=γ, c_I=c_I, c_u=c_u, T=T, Δt=Δt)
    hsol = solve_nash_mfg(hp; maxiter=300, tol=1e-8)
    @test gsol.converged && hsol.converged
    @test abs(gsol.cost - hsol.cost) / hsol.cost < 1e-3
    @test maximum(abs(gsol.u_traj[t][1] - hsol.u_traj[t][1])
                  for t in eachindex(gsol.u_traj)) < 1e-2

    # SO: same numeric costate on both sides → machine-precision agreement.
    gso = to_mfg_problem(g; T=T, Δt=Δt, type=:social_optimum)
    gssol = solve_social_optimum(gso; maxiter=300, tol=1e-8)
    hso = sir_npi_social_optimum(; β=β, γ=γ, c_I=c_I, c_u=c_u, T=T, Δt=Δt)
    hssol = solve_social_optimum(hso; maxiter=300, tol=1e-8)
    @test abs(gssol.cost - hssol.cost) / hssol.cost < 1e-9

    # And the welfare ordering the whole framework rests on:
    @test gssol.cost <= gsol.cost + 1e-9   # PoA ≥ 1
end
