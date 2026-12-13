using Documenter
using AlgebraicGames

DocMeta.setdocmeta!(
    AlgebraicGames, :DocTestSetup, :(using AlgebraicGames);
    recursive = true
)

function tutorial_pages()
    dir = joinpath(@__DIR__, "src", "tutorials")
    isdir(dir) || return Pair{String, String}[]
    files = sort(filter(f -> endswith(f, ".md"), readdir(dir)))
    return map(files) do f
        title = f
        for line in eachline(joinpath(dir, f))
            m = match(r"^#\s+(.*)", line)
            if m !== nothing
                title = String(strip(m.captures[1]))
                break
            end
        end
        return title => "tutorials/" * f
    end
end

pages = Any[
    "Home" => "index.md",
    "Architecture & ecorecipes Integration" => "architecture.md",
]
tutorials = tutorial_pages()
isempty(tutorials) || push!(pages, "Tutorials" => tutorials)
push!(pages, "API Reference" => "api.md")

makedocs(;
    modules = [AlgebraicGames],
    sitename = "AlgebraicGames.jl",
    authors = "Simon Frost",
    repo = Documenter.Remotes.GitHub("ecorecipes", "AlgebraicGames.jl"),
    format = Documenter.HTML(;
        prettyurls = get(ENV, "CI", "false") == "true",
        canonical = "https://ecorecipes.github.io/AlgebraicGames.jl",
        edit_link = "main",
        size_threshold = 512 * 1024,
        size_threshold_warn = 300 * 1024
    ),
    pages = pages,
    checkdocs = :exports,
    warnonly = false,
)

if !("--no-deploy" in ARGS)
    deploydocs(;
        repo = "github.com/ecorecipes/AlgebraicGames.jl.git",
        devbranch = "main",
    )
end
