@testset "Bridge 8 — contraction / Banach fixed-point theory" begin
    # Scalar contraction br(m) = q·m + c has fixed point c/(1-q), modulus |q|.
    q, c = 0.5, 2.0
    br = m -> q * m + c
    cert = contraction_certificate(br, 0.0)
    @test cert.modulus ≈ q atol = 1.0e-3
    @test cert.is_contraction && cert.unique

    sol = picard(br, 0.0; damping = 1.0, tol = 1.0e-12, maxiter = 500)
    @test sol.converged
    @test sol.fixedpoint ≈ c / (1 - q) atol = 1.0e-8          # == 4.0
    @test geometric_rate(sol.history) ≈ q atol = 1.0e-2        # empirical rate ≈ q

    # A non-contraction (|q| > 1) is correctly flagged.
    @test !contraction_certificate(m -> 1.5 * m + 1.0, 0.0).is_contraction

    # Vector contraction: diagonal map, modulus = max|qᵢ| (sup-norm Lipschitz).
    qv = [0.4, 0.7, 0.2]
    cv = [1.0, -2.0, 0.5]
    brv = m -> qv .* m .+ cv
    @test contraction_modulus(brv, zeros(3)) ≈ maximum(qv) atol = 1.0e-3
    solv = picard(brv, zeros(3); tol = 1.0e-12, maxiter = 2000)
    @test solv.converged
    @test solv.fixedpoint ≈ cv ./ (1 .- qv) atol = 1.0e-7

    # Consistency with the existing mean_field_trace combinator.
    mft = mean_field_trace(br, 0.0; damping = 1.0, tol = 1.0e-12, maxiter = 500)
    @test mft.converged
    @test mft.fixedpoint ≈ sol.fixedpoint atol = 1.0e-8
end
