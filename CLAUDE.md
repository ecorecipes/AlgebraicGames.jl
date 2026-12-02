# AlgebraicGames.jl

Compositional game theory, Catlab-backed open game nets, policy institutions, profunctor
coupling, mean-field game solvers, and Lean 4.30 formal proofs (`proofs/`) in the
`ecorecipes` Julia ecosystem.

## Commands

- Core tests (including `Aqua.test_all`, `JET.test_package`, and P0/P1 regression tests):
  ```bash
  julia +1.13 --project=. -e 'using Pkg; Pkg.test()'
  ```
- Ecosystem bridge tests (7 `ecorecipes` extensions + clash-free simultaneous import):
  ```bash
  julia +1.13 --project=test/bridges test/bridges/runtests.jl
  ```
- Documentation (strict, 0 warnings):
  ```bash
  julia +1.13 --project=docs docs/make.jl --no-deploy
  ```
- Lean 4.30 proofs, fail-closed axiom audit, and ShadowBench SA-PASS shadows
  (ALWAYS run from inside `proofs/` so `elan` uses `v4.30.0`):
  ```bash
  cd proofs && make build && make audit && make shadows
  ```

## Conventions

- Julia `1.13`; formatting via `Runic.jl` (`julia +1.13 --project=@runic -m Runic --inplace .`).
- Structured exceptions subtype `AlgebraicGamesError` (`src/Errors.jl`); no bare `error(...)`.
- Never shadow `Catlab.⊕` or clash with `ecorecipes` exports (`is_game_equilibrium`,
  `apply_institution`, `report_observation`, `update_game_belief`, `stratify_game_net`,
  `add_game_decision!`, `ngame_states`, `game_state_index`).
- Lean modules use explicit Mathlib imports (never bare `import Mathlib`),
  `set_option autoImplicit false`, 100% coverage in `Audit.lean`, and SA-PASS
  `Shadows/*.lean` modules verified by `scripts/check_shadows.py`.
