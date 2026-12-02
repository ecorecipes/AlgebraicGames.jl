@testset "Bridge 1 — compositional local-rewiring of epidemic game nets" begin
    sir = sir_game(; β = 0.5, γ = 0.25)            # S+I→I+I, I→R

    # SIR → SEIR is a LOCAL refinement: gains E and an illness transition.
    seir = sir_to_seir(sir; σ = 0.2)
    @test :E in seir.dynamics.states
    @test :illness in [t.name for t in seir.dynamics.transitions]
    inf = seir.dynamics.transitions[
        findfirst(
            t -> t.name == :infection,
            seir.dynamics.transitions
        ),
    ]
    @test sort(inf.outputs) == [:E, :I]      # S+I → E+I (newly infected go latent)
    rec = seir.dynamics.transitions[
        findfirst(
            t -> t.name == :recovery,
            seir.dynamics.transitions
        ),
    ]
    @test rec.inputs == [:I] && rec.outputs == [:R]   # recovery untouched (locality)

    # The refined vector field IS the SEIR dynamics, and conserves mass.
    β, γ, σ = 0.5, 0.25, 0.2
    vf = generate_vectorfield(seir)
    idx = Dict(s => i for (i, s) in enumerate(seir.dynamics.states))
    m = zeros(length(seir.dynamics.states))
    m[idx[:S]], m[idx[:E]], m[idx[:I]], m[idx[:R]] = 0.7, 0.1, 0.15, 0.05
    dm = vf(m, Float64[], 0.0)
    S, E, I = m[idx[:S]], m[idx[:E]], m[idx[:I]]
    @test dm[idx[:S]] ≈ -β * S * I atol = 1.0e-12
    @test dm[idx[:E]] ≈ β * S * I - σ * E atol = 1.0e-12
    @test dm[idx[:I]] ≈ σ * E - γ * I atol = 1.0e-12
    @test dm[idx[:R]] ≈ γ * I atol = 1.0e-12
    @test abs(sum(dm)) < 1.0e-12            # conservation

    # retarget_control: move a player's control from one transition to another.
    g = nash_npi_game()                    # :distancing scales :infection (:complement)
    g2 = retarget_control(g, :distancing, :recovery; modifier = :direct)
    links = [(cl.decision, cl.transition, cl.modifier) for cl in g2.dynamics.control_links]
    @test (:distancing, :recovery, :direct) in links
    @test !any(cl == (:distancing, :infection, :complement) for cl in links)

    # relabel: pure renaming preserves structure and conservation.
    r = relabel(sir, Dict(:S => :Sus, :R => :Rec))
    @test :Sus in r.dynamics.states && :Rec in r.dynamics.states &&
        !(:S in r.dynamics.states)
    vfr = generate_vectorfield(r)
    @test abs(sum(vfr(fill(0.3, 3), Float64[], 0.0))) < 1.0e-12
end
