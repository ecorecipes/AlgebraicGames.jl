# AlgebraicGames.jl — Lean 4.30 Proofs & SA-PASS Semantic Alignment

Machine-checked Lean 4.30 formalisation of compositional game theory, open game nets,
policy institutions, profunctor coends, coarse-graining error bounds, mean-field game
fixed-point/externality theory, cooperative TU games, VCG procurement auctions, and
PROMETHEE/Schulze social choice for `AlgebraicGames.jl`.

## Highlights

- **20 Lean 4.30 modules** in `AlgebraicGamesProofs/` with `set_option autoImplicit false`,
  targeted Mathlib imports (zero bare `import Mathlib`), and zero warnings under `--wfail`.
- **100% axiom audit** (`Audit.lean` + fail-closed `scripts/audit.py`): all **218 theorems**
  depend exclusively on `{propext, Classical.choice, Quot.sound}`.
- **ShadowBench SA-PASS suite** (`AlgebraicGamesProofs/Shadows/*.lean` + `shadows.json` +
  fail-closed `scripts/check_shadows.py`, [arXiv:2608.29270v1](https://arxiv.org/html/2608.29270v1)):
  **10/10 claims (100.0%)**, **36 atomic shadows**, **56 verified Forward/Backward/Anchor
  declarations**.

## Building & Auditing

Always invoke `lake` from inside `proofs/` so `elan` selects `leanprover/lean4:v4.30.0`:

```bash
cd proofs
make build
make audit
make shadows
```
