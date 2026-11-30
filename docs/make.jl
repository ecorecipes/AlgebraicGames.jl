using Documenter
using AlgebraicGames

DocMeta.setdocmeta!(AlgebraicGames, :DocTestSetup, :(using AlgebraicGames);
                    recursive=true)

makedocs(;
         modules=[AlgebraicGames],
         sitename="AlgebraicGames.jl",
         authors="Simon Frost",
         repo=Documenter.Remotes.GitHub("ecorecipes", "AlgebraicGames.jl"),
         format=Documenter.HTML(;
                                prettyurls=get(ENV, "CI", "false") == "true",
                                canonical="https://ecorecipes.github.io/AlgebraicGames.jl",
                                edit_link="main",
                                size_threshold=512 * 1024,
                                size_threshold_warn=300 * 1024),
         pages=["Home" => "index.md",
                "Architecture & ecorecipes Integration" => "architecture.md",
                "API Reference" => "api.md"],
         checkdocs=:exports,
         warnonly=false,)

if !("--no-deploy" in ARGS)
    deploydocs(;
               repo="github.com/ecorecipes/AlgebraicGames.jl.git",
               devbranch="main",)
end
