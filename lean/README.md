# Lean 4 check (partial)

This is **not** a Lean proof of the theorem. It checks the algebraic and logical parts of the paper.
Analytic and numerical facts appear as explicit hypotheses. Core Lean only (no Mathlib), over an arbitrary
linearly ordered field, so the real numbers are included once Mathlib supplies the instances.

| Theorem | Paper | What Lean checks |
|---|---|---|
| `certificate_sound` | certificate proposition | a valid multiplier vector rules out every mass vector |
| `check_sound` | the computed certificates | a successful integer check rules out every mass vector |
| `covered` | subdivision | the leaves of a bisection tree cover the root box |
| `subthreshold` | Wang's threshold lemma | with its stated hypotheses, `κ ≤ 3/4` forces equal masses |
| `small_mass` | small-mass bound | an exact sum-of-squares certificate gives `f < 3/8` when one mass is at most 1/64 |
| `masses_large` | mass corollary | every mass exceeds 1/64, given the variational hypotheses |
| `gap_lower` | gap lemma | factor 15 between neighbouring gaps bounds every gap from below |
| `main_conditional` | final proof | leaf-by-leaf facts imply that every solution is regular |

**Not checked in Lean:** the reduction of the equations, the variational lemma (unique minimiser), the trigonometric
bounds (including that the certificate inequalities bound each box) and the Krawczyk test. These are checked
numerically with interval arithmetic by the programs in `code/`.

Workflows: `lean.yml` builds these files, rejects `sorry`, `admit`, `native_decide` and user axioms and prints the
axioms used. `verify.yml` (`ci/verify_all.sh`) additionally recomputes everything and lets the Lean kernel check
the integer arithmetic of every certificate. The full workflow is documented in the repository-level README.
