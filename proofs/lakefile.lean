import Lake
open Lake DSL

package AlgebraicGamesProofs where
  leanOptions := #[⟨`pp.unicode.fun, true⟩]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "v4.20.0"

@[default_target]
lean_lib AlgebraicGamesProofs where
  srcDir := "."
