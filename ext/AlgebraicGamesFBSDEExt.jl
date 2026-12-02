module AlgebraicGamesFBSDEExt

using AlgebraicGames
using AlgebraicGames: FBSDEEquation, FBSDESolution,
    nstates_eq, nlambda, qmatrix, get_a_hat_S,
    driver_f, reg_driver_f, reg_terminal_g,
    step_X, step_X_seird, sample_x0_sir, sample_x0_seird,
    states_to_onehot, empirical_dist
using Enzyme
using Lux
using Optimisers
using Printf
using Random
using Statistics: mean

function _make_fbsde_model_impl(Nstates::Int, n_lambda::Int; n_hidden = 100, extra_y0 = true)
    init_h = (rng, dims...) -> randn(rng, Float32, dims...) .* 0.5f0
    init_out = Lux.glorot_uniform
    init_b = Lux.zeros32

    y0_layers = if extra_y0
        Lux.Chain(
            Lux.Dense(Nstates => 4, sigmoid; init_weight = init_h, init_bias = init_b),
            Lux.Dense(4 => n_hidden, sigmoid; init_weight = init_h, init_bias = init_b),
            Lux.Dense(
                n_hidden => n_hidden, sigmoid; init_weight = init_h,
                init_bias = init_b
            ),
            Lux.Dense(
                n_hidden => n_hidden, sigmoid; init_weight = init_h,
                init_bias = init_b
            ),
            Lux.Dense(
                n_hidden => n_hidden, sigmoid; init_weight = init_h,
                init_bias = init_b
            ),
            Lux.Dense(n_hidden => 1, relu; init_weight = init_out, init_bias = init_b)
        )
    else
        Lux.Chain(
            Lux.Dense(Nstates => 4, sigmoid; init_weight = init_h, init_bias = init_b),
            Lux.Dense(4 => n_hidden, sigmoid; init_weight = init_h, init_bias = init_b),
            Lux.Dense(
                n_hidden => n_hidden, sigmoid; init_weight = init_h,
                init_bias = init_b
            ),
            Lux.Dense(
                n_hidden => n_hidden, sigmoid; init_weight = init_h,
                init_bias = init_b
            ),
            Lux.Dense(n_hidden => 1, relu; init_weight = init_out, init_bias = init_b)
        )
    end

    z_net = if extra_y0
        Lux.Chain(
            Lux.Dense(
                Nstates + 1 => 4, sigmoid; init_weight = init_h,
                init_bias = init_b
            ),
            Lux.Dense(4 => n_hidden, sigmoid; init_weight = init_h, init_bias = init_b),
            Lux.Dense(
                n_hidden => n_hidden, sigmoid; init_weight = init_h,
                init_bias = init_b
            ),
            Lux.Dense(
                n_hidden => n_hidden, sigmoid; init_weight = init_h,
                init_bias = init_b
            ),
            Lux.Dense(
                n_hidden => n_hidden, sigmoid; init_weight = init_h,
                init_bias = init_b
            ),
            Lux.Dense(n_hidden => Nstates; init_weight = init_out, init_bias = init_b)
        )
    else
        Lux.Chain(
            Lux.Dense(
                Nstates + 1 => 4, sigmoid; init_weight = init_h,
                init_bias = init_b
            ),
            Lux.Dense(4 => n_hidden, sigmoid; init_weight = init_h, init_bias = init_b),
            Lux.Dense(
                n_hidden => n_hidden, sigmoid; init_weight = init_h,
                init_bias = init_b
            ),
            Lux.Dense(
                n_hidden => n_hidden, sigmoid; init_weight = init_h,
                init_bias = init_b
            ),
            Lux.Dense(n_hidden => Nstates; init_weight = init_out, init_bias = init_b)
        )
    end

    lambda_layers = if extra_y0
        Lux.Chain(
            Lux.Dense(1 => 4, sigmoid; init_weight = init_h, init_bias = init_b),
            Lux.Dense(4 => n_hidden, sigmoid; init_weight = init_h, init_bias = init_b),
            Lux.Dense(
                n_hidden => n_hidden, sigmoid; init_weight = init_h,
                init_bias = init_b
            ),
            Lux.Dense(
                n_hidden => n_hidden, sigmoid; init_weight = init_h,
                init_bias = init_b
            ),
            Lux.Dense(
                n_hidden => n_hidden, sigmoid; init_weight = init_h,
                init_bias = init_b
            ),
            Lux.Dense(
                n_hidden => n_lambda, sigmoid; init_weight = init_out,
                init_bias = init_b
            )
        )
    else
        Lux.Chain(
            Lux.Dense(1 => 4, sigmoid; init_weight = init_h, init_bias = init_b),
            Lux.Dense(4 => n_hidden, sigmoid; init_weight = init_h, init_bias = init_b),
            Lux.Dense(
                n_hidden => n_hidden, sigmoid; init_weight = init_h,
                init_bias = init_b
            ),
            Lux.Dense(
                n_hidden => n_hidden, sigmoid; init_weight = init_h,
                init_bias = init_b
            ),
            Lux.Dense(
                n_hidden => n_lambda, sigmoid; init_weight = init_out,
                init_bias = init_b
            )
        )
    end

    return @compact(y0_net = y0_layers, z_net = z_net, lambda_net = lambda_layers) do inputs
        x0, xz, xl = inputs
        @return (y0 = .-y0_net(x0), z = z_net(xz), lambda = lambda_net(xl))
    end
end

function _solve_fbsde_stackelberg_impl(
        eq::FBSDEEquation;
        T::Float64 = 30.0,
        m0::Vector{Float64} = [0.9, 0.1, 0.0],
        batch_size::Int = 40,
        valid_size::Int = 80,
        n_maxstep::Int = 300,
        seed::Int = 1,
        verbose::Bool = true,
        n_hidden::Int = 100,
        lr_boundaries::Vector{Int} = [100, 200],
        lr_values::Vector{Float64} = [1.0e-4, 1.0e-6, 1.0e-6]
    )
    Ns = nstates_eq(eq)
    Nl = nlambda(eq)
    rng = Random.MersenneTwister(seed)

    model = _make_fbsde_model_impl(Ns, Nl; n_hidden = n_hidden, extra_y0 = (Ns == 3))
    ps, st = Lux.setup(rng, model)

    function get_lr(step)
        for i in length(lr_boundaries):-1:1
            if step >= lr_boundaries[i]
                return lr_values[i + 1]
            end
        end
        return lr_values[1]
    end

    opt = Optimisers.Adam(lr_values[1])
    Nmax_iter = 100_000

    function forward_pass_eval(ps, st, n_samples)
        states = Ns == 3 ? sample_x0_sir(n_samples, m0) : sample_x0_seird(n_samples, m0)
        X = states_to_onehot(states, Ns)
        P = empirical_dist(states, Ns)

        outs, _ = Lux.apply(
            model,
            (
                permutedims(X),
                vcat(permutedims(X), fill(Float32(0), 1, n_samples)),
                reshape(Float32[0], 1, 1),
            ), ps, st
        )
        Y = Float64.(permutedims(outs.y0))
        Z = permutedims(outs.z)
        Λ = vec(outs.lambda)

        aI = Ns == 3 ? Λ[2] : Λ[end]
        aS = get_a_hat_S(eq, P, Z, aI, X, Λ, states)

        prop_paths = Dict{String, Vector{Float64}}()
        for i in 1:Ns
            prop_paths["state_$i"] = Float64[P[i]]
        end
        t_path = Float64[0.0]
        lambda_path = [Float64.(Λ)]
        a_hat_path = Float64[aS]

        t = 0.0
        reg_cost = 0.0

        for _ in 1:Nmax_iter
            infected_idx = Ns == 3 ? 2 : 3
            if P[infected_idx] < 1.0e-6
                break
            end

            T_sample = -log.(rand(rng, n_samples))
            if Ns == 3
                states_next, Δt, _ = step_X(eq, states, T_sample, P, aS, aI, T)
            else
                states_next, Δt, _ = step_X_seird(
                    eq, states, T_sample, P, aS, aI, T;
                    rng = rng
                )
            end

            if t + Δt >= T
                break
            end
            t += Δt

            X_next = states_to_onehot(states_next, Ns)
            P_next = empirical_dist(states_next, Ns)
            Q = qmatrix(eq, P, aS, aI)
            ΔM = Float64.(X_next - X) - Float64.(X) * Q * Δt
            drv = driver_f(eq, states, Z, P, aI, Λ, n_samples)
            Y = Y .- reshape(drv, :, 1) .* Δt .+
                reshape(sum(Float64.(Z) .* ΔM; dims = 2), :, 1)
            reg_cost += reg_driver_f(eq, Λ, P) * Δt

            states = states_next
            X = X_next
            P = P_next

            t_f32 = Float32(t)
            outs2, _ = Lux.apply(
                model,
                (
                    permutedims(X),
                    vcat(permutedims(X), fill(t_f32, 1, n_samples)),
                    reshape(Float32[t_f32], 1, 1),
                ), ps, st
            )
            Z = permutedims(outs2.z)
            Λ = vec(outs2.lambda)
            aI = Ns == 3 ? Λ[2] : Λ[end]
            aS = get_a_hat_S(eq, P, Z, aI, X, Λ, states)

            for i in 1:Ns
                push!(prop_paths["state_$i"], P[i])
            end
            push!(t_path, t)
            push!(lambda_path, Float64.(Λ))
            push!(a_hat_path, aS)
        end

        reg_cost += reg_driver_f(eq, Λ, P) * max(0.0, T - t) + reg_terminal_g(eq, P) -
            mean(Y)
        return FBSDESolution(
            prop_paths, t_path, lambda_path, a_hat_path, Float64[],
            reg_cost
        )
    end

    function obj_fn(model_inner, ps_inner, st_inner, data)
        local_rng = data
        n = batch_size

        states = Ns == 3 ? sample_x0_sir(n, m0) : sample_x0_seird(n, m0)
        X = states_to_onehot(states, Ns)
        P = empirical_dist(states, Ns)

        outs, st_out = Lux.apply(
            model_inner,
            (
                permutedims(X),
                vcat(permutedims(X), fill(Float32(0), 1, n)),
                reshape(Float32[0], 1, 1),
            ), ps_inner, st_inner
        )
        Y = permutedims(outs.y0)
        Z = permutedims(outs.z)
        Λ = vec(outs.lambda)

        aI = Ns == 3 ? Λ[2] : Λ[end]
        aS = get_a_hat_S(eq, P, Float64.(Z), Float64(aI), X, Float64.(Λ), states)

        t = Float32(0)
        reg_cost = Float32(0)

        T_sample = -log.(rand(local_rng, n))
        if Ns == 3
            states_next, Δt, _ = step_X(
                eq, states, T_sample, P, Float64(aS), Float64(aI),
                T
            )
        else
            states_next, Δt, _ = step_X_seird(
                eq, states, T_sample, P, Float64(aS),
                Float64(aI), T; rng = local_rng
            )
        end
        X_next = states_to_onehot(states_next, Ns)
        Δt_f = Float32(Δt)
        Q = Float32.(qmatrix(eq, P, Float64(aS), Float64(aI)))
        ΔM = (X_next - X) - X * Q * Δt_f
        drv = Float32.(driver_f(eq, states, Float64.(Z), P, Float64(aI), Float64.(Λ), n))
        Y = Y .- reshape(drv, :, 1) .* Δt_f .+
            reshape(sum(Z .* Float32.(ΔM); dims = 2), :, 1)
        reg_cost += Float32(reg_driver_f(eq, Float64.(Λ), P)) * Δt_f
        t += Δt_f

        states = states_next
        X = X_next
        P = empirical_dist(states, Ns)

        for _ in 1:Nmax_iter
            infected_idx = Ns == 3 ? 2 : 3
            if P[infected_idx] < 1.0e-6
                break
            end

            t_stack = fill(Float32(t), 1, n)
            outs2, _ = Lux.apply(
                model_inner,
                (
                    permutedims(X), vcat(permutedims(X), t_stack),
                    reshape(Float32[Float32(t)], 1, 1),
                ), ps_inner, st_inner
            )
            Z = permutedims(outs2.z)
            Λ = vec(outs2.lambda)
            aI = Ns == 3 ? Λ[2] : Λ[end]
            aS = get_a_hat_S(eq, P, Float64.(Z), Float64(aI), X, Float64.(Λ), states)

            T_sample = -log.(rand(local_rng, n))
            if Ns == 3
                states_next, Δt, _ = step_X(
                    eq, states, T_sample, P, Float64(aS),
                    Float64(aI), T
                )
            else
                states_next, Δt, _ = step_X_seird(
                    eq, states, T_sample, P, Float64(aS),
                    Float64(aI), T; rng = local_rng
                )
            end

            Δt_f = Float32(Δt)
            if Float64(t + Δt_f) >= T
                break
            end
            t += Δt_f

            X_next = states_to_onehot(states_next, Ns)
            P_next = empirical_dist(states_next, Ns)
            Q = Float32.(qmatrix(eq, P, Float64(aS), Float64(aI)))
            ΔM = (X_next - X) - X * Q * Δt_f
            drv = Float32.(
                driver_f(
                    eq, states, Float64.(Z), P, Float64(aI), Float64.(Λ),
                    n
                )
            )
            Y = Y .- reshape(drv, :, 1) .* Δt_f .+
                reshape(sum(Z .* Float32.(ΔM); dims = 2), :, 1)
            reg_cost += Float32(reg_driver_f(eq, Float64.(Λ), P)) * Δt_f

            states = states_next
            X = X_next
            P = P_next
        end

        reg_cost += Float32(reg_driver_f(eq, Float64.(Λ), P)) * max(0.0f0, Float32(T) - t)
        reg_cost += Float32(reg_terminal_g(eq, P))
        loss = reg_cost - mean(Y)

        return loss, st_out, (;)
    end

    loss_history = Float64[]
    ts = Lux.Training.TrainState(model, ps, st, opt)

    val_sol = forward_pass_eval(ps, st, valid_size)
    push!(loss_history, val_sol.final_loss)
    if verbose
        @printf("step: %5d, loss: %.4e\n", 0, val_sol.final_loss)
    end

    for step in 1:n_maxstep
        new_lr = get_lr(step)
        Optimisers.adjust!(ts.optimizer_state, new_lr)

        data_rng = Random.MersenneTwister(seed + step)
        grads, _, _, ts = Lux.Training.compute_gradients(AutoEnzyme(), obj_fn, data_rng, ts)
        ts = Lux.Training.apply_gradients!(ts, grads)

        if step == 1 || step % 5 == 0
            val_sol = forward_pass_eval(ts.parameters, ts.states, valid_size)
            push!(loss_history, val_sol.final_loss)
            if verbose
                @printf("step: %5d, loss: %.4e\n", step, val_sol.final_loss)
            end
        end
    end

    final_sol = forward_pass_eval(ts.parameters, ts.states, valid_size)
    return FBSDESolution(
        final_sol.prop_paths, final_sol.t_path, final_sol.lambda_path,
        final_sol.a_hat_S_path, loss_history, final_sol.final_loss
    )
end

end # module AlgebraicGamesFBSDEExt
