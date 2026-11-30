# Tests for the source-faithful FBSDE stochastic solver
using AlgebraicGames
using AlgebraicGames: qrates, qmatrix, get_dZ, get_a_hat_S, driver_f,
                      reg_driver_f, reg_terminal_g, step_X, step_X_seird,
                      nstates_eq, nlambda, sample_x0_sir, sample_x0_seird,
                      states_to_onehot, empirical_dist, make_fbsde_model,
                      SIRContactEquation, SEIRDContactEquation
using Test
using LinearAlgebra: I as eye

# ============================================================================
# Unit tests for equation types and helpers
# ============================================================================

@testset "SIRContactEquation construction" begin
    eq = SIRContactEquation(0.25, 0.1, 0.0, 0.5, 10.0, 1.0, [0.2, 1.0], [1.0, 0.7])
    @test nstates_eq(eq) == 3
    @test nlambda(eq) == 2
    @test eq.β == 0.25
    @test eq.γ == 0.1
    @test eq.κ == 0.0
end

@testset "SEIRDContactEquation construction" begin
    eq = SEIRDContactEquation(0.25, 0.1, 2.0, 0.01, 0.01, 1.0, 10.0, 1.0, 20.0, 20.0,
                              [0.2, 0.2, 1.0], [1.0, 1.0, 0.7])
    @test nstates_eq(eq) == 5
    @test nlambda(eq) == 3
    @test eq.LAM == 2.0
    @test eq.δ == 0.01
    @test eq.η == 0.01
end

@testset "SIR qrates and qmatrix" begin
    eq = SIRContactEquation(0.25, 0.1, 0.0, 0.5, 10.0, 1.0, [0.2, 1.0], [1.0, 0.7])
    P = [0.9, 0.1, 0.0]
    aS = 0.8
    aI = 0.7

    # qrates: S particles should have β·P[I]·aS·aI, I particles γ, R particles κ=0
    states = [1, 1, 2]
    rates = qrates(eq, states, P, aS, aI)
    expected_S = 0.25 * 0.1 * 0.8 * 0.7
    @test rates[1] ≈ expected_S
    @test rates[2] ≈ expected_S
    @test rates[3] ≈ 0.1  # γ

    # qmatrix
    Q = qmatrix(eq, P, aS, aI)
    @test size(Q) == (3, 3)
    r01 = 0.25 * 0.1 * 0.8 * 0.7
    @test Q[1, 1] ≈ -r01
    @test Q[1, 2] ≈ r01
    @test Q[2, 2] ≈ -0.1
    @test Q[2, 3] ≈ 0.1
    # Row sums should be zero
    for i in 1:3
        @test sum(Q[i, :]) ≈ 0.0 atol = 1e-15
    end
end

@testset "SEIRD qrates and qmatrix" begin
    eq = SEIRDContactEquation(0.25, 0.1, 2.0, 0.01, 0.01, 1.0, 10.0, 1.0, 20.0, 20.0,
                              [0.2, 0.2, 1.0], [1.0, 1.0, 0.7])
    P = [0.8, 0.0, 0.1, 0.0, 0.1]
    aS = 1.0
    aI = 0.7

    # S particle rate: β·P[I]·aS·aI (P[3] = P[I] = 0.1)
    states = [1, 3, 5]
    rates = qrates(eq, states, P, aS, aI)
    @test rates[1] ≈ 0.25 * 0.1 * 1.0 * 0.7  # S→E
    # I particle rate: combined γ+δ (branching is in step_X_seird, not qrates)
    @test rates[2] ≈ eq.γ + eq.δ
    @test rates[3] ≈ 0.01  # R→S

    # qmatrix: valid CTMC generator for [S=1, E=2, I=3, D=4, R=5]
    Q = qmatrix(eq, P, aS, aI)
    @test size(Q) == (5, 5)
    @test Q[3, 4] ≈ eq.δ   # I -> D (mortality rate δ)
    @test Q[3, 5] ≈ eq.γ   # I -> R (recovery rate γ)
    # D row is absorbing
    @test all(Q[4, :] .== 0.0)
    # R row: waning R -> S at rate η, diagonal -η at col 5
    @test Q[5, 1] ≈ eq.η
    @test Q[5, 5] ≈ -eq.η
    @test Q[5, 4] == 0.0
    # Valid generator: nonnegative off-diagonals and zero row sums
    for i in 1:5
        @test sum(Q[i, :]) ≈ 0.0 atol = 1e-15
        for j in 1:5
            i != j && @test Q[i, j] >= 0.0
        end
    end
end

@testset "SIR get_dZ and get_a_hat_S" begin
    eq = SIRContactEquation(0.25, 0.1, 0.0, 0.5, 10.0, 1.0, [0.2, 1.0], [1.0, 0.7])
    states = [1, 2, 1]  # particles: S, I, S
    Z = Float64[0.5 0.3 0.1; 0.2 0.4 0.1; 0.6 0.2 0.0]
    X = nothing

    # get_dZ: Z[first_S, 1] - Z[first_S, 2] = 0.5 - 0.3
    dZ = get_dZ(eq, Z, X, states)
    @test dZ ≈ 0.2

    # get_a_hat_S: Λ[1] + (1/c_λ)·β·P[I]·aI·dZ
    P = [2 / 3, 1 / 3, 0.0]
    Λ = [0.8, 0.7]
    aI = 0.7
    aS = get_a_hat_S(eq, P, Float64.(Z), aI, X, Float64.(Λ), states)
    expected = 0.8 + (1.0 / 10.0) * 0.25 * (1 / 3) * 0.7 * 0.2
    @test aS ≈ expected
end

@testset "SEIRD get_dZ uses Z_S - Z_E" begin
    eq = SEIRDContactEquation(0.25, 0.1, 2.0, 0.01, 0.01, 1.0, 10.0, 1.0, 20.0, 20.0,
                              [0.2, 0.2, 1.0], [1.0, 1.0, 0.7])
    states = [1, 3, 5]  # S, I, R
    Z = Float64[0.5 0.2 0.8 0.1 0.0; 0.3 0.1 0.4 0.2 0.1; 0.1 0.3 0.2 0.0 0.4]
    X_dummy = nothing

    dZ = get_dZ(eq, Z, X_dummy, states)
    @test dZ ≈ 0.5 - 0.2  # Z[1,1] - Z[1,2] (S -> E)
end

@testset "SIR driver_f" begin
    eq = SIRContactEquation(0.25, 0.1, 0.0, 0.5, 10.0, 1.0, [0.2, 1.0], [1.0, 0.7])
    states = [1, 2, 1]
    P = [2 / 3, 1 / 3, 0.0]
    Λ = [0.8, 0.7]
    aI = 0.7
    Z = Float64[0.5 0.3 0.1; 0.2 0.4 0.1; 0.6 0.2 0.0]

    drv = driver_f(eq, states, Z, P, aI, Λ, 3)
    @test length(drv) == 3
    # S particles have 0.5·c_λ·(Λ[1] - aS)², I particles have cost_I
    @test drv[2] ≈ 0.5  # cost_I for infected
    @test drv[1] >= 0.0  # cost for S
    @test drv[3] >= 0.0  # cost for S
end

@testset "SIR reg_driver_f and reg_terminal_g" begin
    eq = SIRContactEquation(0.25, 0.1, 0.0, 0.5, 10.0, 1.0, [0.2, 1.0], [1.0, 0.7])
    Λ = [1.0, 0.7]  # at goal → penalty should be zero from reg terms
    P = [0.9, 0.1, 0.0]

    cost = reg_driver_f(eq, Λ, P)
    @test cost ≈ 0.5 * 1.0 * 0.1^2  # only clog·P[I]² since Λ = λ_goal

    @test reg_terminal_g(eq, P) ≈ 0.0  # SIR has no terminal cost
end

@testset "SEIRD reg_driver_f and reg_terminal_g" begin
    eq = SEIRDContactEquation(0.25, 0.1, 2.0, 0.01, 0.01, 1.0, 10.0, 1.0, 20.0, 20.0,
                              [0.2, 0.2, 1.0], [1.0, 1.0, 0.7])
    Λ = [1.0, 1.0, 0.7]  # at goal
    P = [0.8, 0.05, 0.1, 0.0, 0.05]

    cost = reg_driver_f(eq, Λ, P)
    @test cost ≈ 0.5 * 1.0 * 0.1^2  # c_sq * P[I]^2 (P[3] = 0.1)

    # Terminal cost: regcost_D * P[D]
    P_with_dead = [0.7, 0.0, 0.05, 0.15, 0.1]
    @test reg_terminal_g(eq, P_with_dead) ≈ 20.0 * 0.15
end

@testset "SIR step_X (Gillespie)" begin
    eq = SIRContactEquation(0.25, 0.1, 0.0, 0.5, 10.0, 1.0, [0.2, 1.0], [1.0, 0.7])
    states = [1, 1, 2]  # S, S, I
    P = [2 / 3, 1 / 3, 0.0]
    aS = 0.8
    aI = 0.7
    T_sample = [1.0, 2.0, 0.5]  # Exponential samples

    states_next, Δt, i_star = step_X(eq, states, T_sample, P, aS, aI, 30.0)
    @test length(states_next) == 3
    @test Δt > 0.0
    @test i_star in 1:3
    # Exactly one particle should change state
    changes = sum(states_next .!= states)
    @test changes == 1
    # State transitions are cyclic: 1→2, 2→3
    changed_idx = findfirst(states_next .!= states)
    if states[changed_idx] == 1
        @test states_next[changed_idx] == 2
    elseif states[changed_idx] == 2
        @test states_next[changed_idx] == 3
    end
end

@testset "SEIRD step_X_seird (branching)" begin
    eq = SEIRDContactEquation(0.25, 0.1, 2.0, 0.01, 0.01, 1.0, 10.0, 1.0, 20.0, 20.0,
                              [0.2, 0.2, 1.0], [1.0, 1.0, 0.7])
    states = [1, 2, 3, 5]  # S, E, I, R
    P = [0.25, 0.25, 0.25, 0.0, 0.25]
    aS = 1.0
    aI = 0.7
    T_sample = [0.5, 0.3, 0.1, 0.8]

    states_next, Δt, i_star = step_X_seird(eq, states, T_sample, P, aS, aI, 30.0)
    @test length(states_next) == 4
    @test Δt > 0.0
    @test i_star in 1:4
    # Exactly one particle should change
    changes = sum(states_next .!= states)
    @test changes == 1
    # Valid transitions
    changed_idx = findfirst(states_next .!= states)
    s = states[changed_idx]
    s_next = states_next[changed_idx]
    if s == 1
        @test s_next == 2  # S→E
    elseif s == 2
        @test s_next == 3  # E→I
    elseif s == 3
        @test s_next ∈ [4, 5]  # I→D or I→R
    elseif s == 5
        @test s_next == 1  # R→S
    end
end

# ============================================================================
# Particle state helpers
# ============================================================================

@testset "sample_x0_sir" begin
    m0 = [0.9, 0.1, 0.0]
    states = sample_x0_sir(40, m0)
    @test length(states) == 40
    @test count(==(1), states) == 36  # 0.9 * 40
    @test count(==(2), states) == 4   # 0.1 * 40
    @test count(==(3), states) == 0
end

@testset "sample_x0_seird" begin
    m0 = [0.9, 0.0, 0.1, 0.0, 0.0]
    states = sample_x0_seird(40, m0)
    @test length(states) == 40
    @test count(==(1), states) == 36  # S
    @test count(==(3), states) == 4   # I (uses m0[3])
end

@testset "states_to_onehot" begin
    states = [1, 3, 2]
    X = states_to_onehot(states, 3)
    @test size(X) == (3, 3)
    @test X[1, :] == Float32[1, 0, 0]
    @test X[2, :] == Float32[0, 0, 1]
    @test X[3, :] == Float32[0, 1, 0]
end

@testset "empirical_dist" begin
    states = [1, 1, 2, 1, 3]
    P = empirical_dist(states, 3)
    @test P ≈ [0.6, 0.2, 0.2]
end

# ============================================================================
# Neural network model (requires AlgebraicGamesFBSDEExt)
# ============================================================================

if get(ENV, "AG_TEST_FBSDE", "false") == "true"
    using Lux, Optimisers, Enzyme, Random

    @testset "make_fbsde_model SIR" begin
        rng = Random.MersenneTwister(42)

        model = make_fbsde_model(3, 2; n_hidden=16, extra_y0=true)
        ps, st = Lux.setup(rng, model)

        n = 5
        x0 = randn(Float32, 3, n)
        xz = randn(Float32, 4, n)
        xl = randn(Float32, 1, 1)

        outs, st_new = Lux.apply(model, (x0, xz, xl), ps, st)
        @test size(outs.y0) == (1, n)
        @test size(outs.z) == (3, n)
        @test size(outs.lambda) == (2, 1)
        # Y0 should be non-positive (negated relu output)
        @test all(outs.y0 .<= 0)
        # Lambda should be in [0, 1] (sigmoid output)
        @test all(0 .<= outs.lambda .<= 1)
    end

    @testset "make_fbsde_model SEIRD" begin
        rng = Random.MersenneTwister(42)

        model = make_fbsde_model(5, 3; n_hidden=16, extra_y0=false)
        ps, st = Lux.setup(rng, model)

        n = 5
        x0 = randn(Float32, 5, n)
        xz = randn(Float32, 6, n)
        xl = randn(Float32, 1, 1)

        outs, st_new = Lux.apply(model, (x0, xz, xl), ps, st)
        @test size(outs.y0) == (1, n)
        @test size(outs.z) == (5, n)
        @test size(outs.lambda) == (3, 1)
        @test all(outs.y0 .<= 0)
        @test all(0 .<= outs.lambda .<= 1)
    end

    # ============================================================================
    # Integration tests: FBSDESolution structure
    # These tests require Enzyme compilation and are memory-intensive.
    # Set ALGEBRAICGAMES_SKIP_FBSDE=1 to skip them.
    # ============================================================================

    if get(ENV, "ALGEBRAICGAMES_SKIP_FBSDE", "") != "1"
        @testset "FBSDE Solver Integration" begin
            # SIR smoke test
            sol = sir_fbsde_stackelberg(; n_maxstep=2, batch_size=10, valid_size=20,
                                        seed=42, verbose=false)
            @test sol isa FBSDESolution
            @test isfinite(sol.final_loss)
            @test length(sol.loss_history) >= 1
            @test length(sol.t_path) >= 2
            @test length(sol.lambda_path) >= 2
            @test length(sol.a_hat_S_path) >= 2
            @test length(sol.lambda_path[1]) == 2
            @test all(all(0 .<= λ .<= 1) for λ in sol.lambda_path)
            @test issorted(sol.t_path)
            @test haskey(sol.prop_paths, "state_1")
            @test haskey(sol.prop_paths, "state_2")
            @test haskey(sol.prop_paths, "state_3")
            # Proportions sum to 1
            for i in eachindex(sol.t_path)
                total = sum(sol.prop_paths["state_$j"][i] for j in 1:3)
                @test total ≈ 1.0 atol = 1e-10
            end
            GC.gc()

            # SEIRD smoke test
            sol2 = seird_fbsde_stackelberg(; n_maxstep=2, batch_size=10, valid_size=20,
                                           seed=42, verbose=false)
            @test sol2 isa FBSDESolution
            @test isfinite(sol2.final_loss)
            @test length(sol2.loss_history) >= 1
            @test length(sol2.t_path) >= 2
            @test length(sol2.lambda_path) >= 2
            @test length(sol2.lambda_path[1]) == 3
            @test all(all(0 .<= λ .<= 1) for λ in sol2.lambda_path)
            @test issorted(sol2.t_path)
            for i in 1:5
                @test haskey(sol2.prop_paths, "state_$i")
            end
            for i in eachindex(sol2.t_path)
                total = sum(sol2.prop_paths["state_$j"][i] for j in 1:5)
                @test total ≈ 1.0 atol = 1e-10
            end
            GC.gc()

            # Deterministic seed reproducibility
            sol3 = sir_fbsde_stackelberg(; n_maxstep=1, batch_size=10, valid_size=20,
                                         seed=123, verbose=false)
            sol4 = sir_fbsde_stackelberg(; n_maxstep=1, batch_size=10, valid_size=20,
                                         seed=123, verbose=false)
            @test sol3.loss_history[1] ≈ sol4.loss_history[1]
            GC.gc()

            # Generic interface
            eq = SIRContactEquation(0.25, 0.1, 0.0, 0.5, 10.0, 1.0, [0.2, 1.0], [1.0, 0.7])
            sol5 = solve_fbsde_stackelberg(eq; T=10.0, m0=[0.9, 0.1, 0.0],
                                           batch_size=10, valid_size=20, n_maxstep=2,
                                           seed=42, verbose=false)
            @test sol5 isa FBSDESolution
            @test isfinite(sol5.final_loss)
        end

    else
        @info "Skipping FBSDE integration tests (ALGEBRAICGAMES_SKIP_FBSDE=1)"
    end

else
    @testset "FBSDE extension stub guard" begin
        eq = SIRContactEquation(0.25, 0.1, 0.0, 0.5, 10.0, 1.0, [0.2, 1.0], [1.0, 0.7])
        @test_throws MissingBridgeExtensionError make_fbsde_model(3, 2)
        @test_throws MissingBridgeExtensionError solve_fbsde_stackelberg(eq; n_maxstep=1,
                                                                         verbose=false)
    end
end
