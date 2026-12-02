using JET
using AlgebraicGames
using Test

@testset "JET static analysis" begin
    JET.test_package(AlgebraicGames; target_modules = (AlgebraicGames,), toplevel_logger = nothing)
end
