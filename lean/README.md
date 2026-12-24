# Lean 4 check (partial)

This is **not** a Lean proof of the theorem. It checks the algebraic and logical backbone of the paper.
Analytic and numerical facts appear as explicit hypotheses of the statements. Core Lean only (no Mathlib),
over an arbitrary linearly ordered field, so the real numbers are included once Mathlib supplies the instances.

| Theorem | Paper | What Lean checks |
|---|---|---|
| `certificate_sound` | certificate proposition | a valid multiplier vector rules out every mass vector |
| `covered` | subdivision | the leaves of a bisection tree cover the root box |
| `subthreshold` | Wang's threshold lemma | with its stated hypotheses, `κ ≤ 3/4` forces equal masses |
| `gap_lower` | gap lemma | factor 15 between neighbouring gaps bounds every gap from below |
| `main_conditional` | final proof | leaf-by-leaf facts imply that every solution is regular |

**Not checked in Lean:** the reduction of the equations, the variational lemma (unique minimiser), the trigonometric
bounds, the small-mass bound, the 45,689 certificates themselves and the Krawczyk test. The small-mass bound and the
certificates are checked outside Lean by `code/verify.py`.

The workflow `.github/workflows/lean.yml` builds these files, rejects `sorry`, `admit`, `native_decide` and
user axioms, and prints the axioms each theorem depends on.
