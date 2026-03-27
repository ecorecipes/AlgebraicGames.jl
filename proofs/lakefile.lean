import Lake
open Lake DSL

package AlgebraicGamesProofs where
  leanOptions := #[⟨`pp.unicode.fun, true⟩]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "master"

require mdgen from git
  "https://github.com/Seasawher/mdgen" @ "main"

@[default_target]
lean_lib AlgebraicGamesProofs where
  srcDir := "."
