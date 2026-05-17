#=
Lenses: the bidirectional computation primitive for open games.

A Lens captures the forward-backward structure shared by:
- Game theory: observations flow forward, utilities flow backward
- Optimal control: states flow forward, costates flow backward
- Automatic differentiation: primals flow forward, adjoints flow backward

Implementation uses continuation-passing: `run(x)` returns `(y, backward)`
where `backward(r)` computes the backward output, with the forward residual
captured in the closure.
=#

"""
    Lens

A bidirectional transformation with forward pass `x → y` and backward pass
`r → s`, where the backward pass may depend on information from the forward
pass (the "residual"), captured via closure.

# Fields
- `run::Function`: `x -> (y, backward)` where `backward(r) -> s`

# Categorical structure
- Identity: `identity_lens()`
- Sequential composition: `compose_seq(l1, l2)` — `l1` then `l2`
- Parallel composition: `compose_par(l1, l2)` — `l1` alongside `l2`
"""
struct Lens
    run::Function
end

"""Run a lens forward and get the backward function."""
function run_lens(l::Lens, x)
    l.run(x)
end

# --- Constructors ---

"""Identity lens: passes input through unchanged in both directions."""
identity_lens() = Lens(x -> (x, identity))

"""Lens from independent forward and backward functions (no shared state)."""
pure_lens(f, g) = Lens(x -> (f(x), g))

"""Lens from get/set pair (classic lens). The backward function has access to
the forward input `x` via closure."""
stateful_lens(get, set) = Lens(x -> (get(x), r -> set(x, r)))

"""Payoff lens: forward maps input to `nothing`, backward returns `f(x)`.
Used to "close" a game by converting forward output into backward payoff."""
payoff_lens(f) = Lens(x -> (nothing, _ -> f(x)))

# --- Composition ---

"""
    compose_seq(l1::Lens, l2::Lens) -> Lens

Sequential composition: `l1` then `l2`.

    Forward:  x →[l1]→ y →[l2]→ z
    Backward: s ←[l1]← r ←[l2]← q
"""
function compose_seq(l1::Lens, l2::Lens)
    Lens(x -> begin
        y, back1 = l1.run(x)
        z, back2 = l2.run(y)
        (z, r -> back1(back2(r)))
    end)
end

"""
    l1 ⋅ l2

Left-to-right categorical composition for lenses. `l1 ⋅ l2` means
run `l1` first, then `l2`. This mirrors `compose_seq(l1, l2)`.
"""
(⋅)(l1::Lens, l2::Lens) = compose_seq(l1, l2)

"""
    l2 ∘ l1

Base Julia's right-to-left composition order for lenses. `l2 ∘ l1`
means run `l1` first, then `l2`.
"""
Base.:∘(l2::Lens, l1::Lens) = compose_seq(l1, l2)

"""
    compose_par(l1::Lens, l2::Lens) -> Lens

Parallel composition: `l1` alongside `l2`.

    Forward:  (x₁, x₂) → (y₁, y₂)
    Backward: (r₁, r₂) → (s₁, s₂)
"""
function compose_par(l1::Lens, l2::Lens)
    Lens(x -> begin
        y1, back1 = l1.run(x[1])
        y2, back2 = l2.run(x[2])
        ((y1, y2), r -> (back1(r[1]), back2(r[2])))
    end)
end

"""
    l1 ⊗ l2

Tensor product / parallel composition for lenses. Equivalent to
`compose_par(l1, l2)`.
"""
(⊗)(l1::Lens, l2::Lens) = compose_par(l1, l2)

"""
    𝟙(Lens)

Identity morphism for the lens category.
"""
𝟙(::Type{Lens}) = identity_lens()

"""
    braid_lens() -> Lens
    braid(Lens) -> Lens

Symmetry morphism for the binary tensor product. It swaps the two forward
components and swaps the two backward components back.
"""
function braid_lens()
    Lens(x -> ((x[2], x[1]), r -> (r[2], r[1])))
end

braid(::Type{Lens}) = braid_lens()

"""Sequential composition of multiple lenses."""
compose_seq(lenses::AbstractVector{Lens}) = reduce(compose_seq, lenses)

"""Parallel composition of multiple lenses."""
function compose_par(lenses::AbstractVector{Lens})
    Lens(x -> begin
        results = [l.run(x[i]) for (i, l) in enumerate(lenses)]
        ys = Tuple(r[1] for r in results)
        backs = [r[2] for r in results]
        (ys, r -> Tuple(backs[i](r[i]) for i in eachindex(backs)))
    end)
end
