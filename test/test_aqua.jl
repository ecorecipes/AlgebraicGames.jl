using Aqua
using AlgebraicGames
using Test

@testset "Aqua package hygiene" begin
    Aqua.test_all(AlgebraicGames)
end
