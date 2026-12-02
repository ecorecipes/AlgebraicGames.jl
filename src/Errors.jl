#=
Errors: structured exception hierarchy for AlgebraicGames.jl.

All public validation, boundary-compatibility, equilibrium-checking, and weak-dependency
extension checks throw typed subtypes of `AlgebraicGamesError` rather than generic `ErrorException`.
=#

"""
    AlgebraicGamesError <: Exception

Abstract root exception type for all domain errors raised by `AlgebraicGames.jl`.
"""
abstract type AlgebraicGamesError <: Exception end

"""
    GameInterfaceMismatchError <: AlgebraicGamesError

Thrown when two game nets, cospans, or open game morphisms have incompatible boundary
interfaces or arities for composition.
"""
struct GameInterfaceMismatchError <: AlgebraicGamesError
    context::String
    detail::String
end

function Base.showerror(io::IO, e::GameInterfaceMismatchError)
    return print(io, "GameInterfaceMismatchError (", e.context, "): ", e.detail)
end

"""
    InvalidGameNetError <: AlgebraicGamesError

Thrown when a game net, control link, transition, stratification typing, or parameter
configuration violates structural invariants.
"""
struct InvalidGameNetError <: AlgebraicGamesError
    detail::String
end

function Base.showerror(io::IO, e::InvalidGameNetError)
    return print(io, "InvalidGameNetError: ", e.detail)
end

"""
    EquilibriumCheckError <: AlgebraicGamesError

Thrown when equilibrium evaluation receives malformed state tuples, empty action sets,
or missing player strategies.
"""
struct EquilibriumCheckError <: AlgebraicGamesError
    detail::String
end

function Base.showerror(io::IO, e::EquilibriumCheckError)
    return print(io, "EquilibriumCheckError: ", e.detail)
end

"""
    MissingBridgeExtensionError <: AlgebraicGamesError

Thrown when a weak-dependency bridge or solver function in `AlgebraicGames` is called
before the required companion package(s) have been loaded.
"""
struct MissingBridgeExtensionError <: AlgebraicGamesError
    method::Symbol
    package::Symbol
end

function Base.showerror(io::IO, e::MissingBridgeExtensionError)
    return print(
        io, "MissingBridgeExtensionError: `", e.method,
        "` requires loading `using ", e.package, "` first."
    )
end
