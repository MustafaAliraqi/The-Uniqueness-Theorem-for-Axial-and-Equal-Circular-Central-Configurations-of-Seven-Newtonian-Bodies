# Uniqueness of the centered co-circular central configuration of seven Newtonian bodies

Author: **Mustafa Tawfiq**

[![Lean check](https://github.com/MustafaAliraqi/centered-cocircular-central-configurations-seven-bodies/actions/workflows/lean.yml/badge.svg)](https://github.com/MustafaAliraqi/centered-cocircular-central-configurations-seven-bodies/actions/workflows/lean.yml)
[![Full verification](https://github.com/MustafaAliraqi/centered-cocircular-central-configurations-seven-bodies/actions/workflows/verify.yml/badge.svg)](https://github.com/MustafaAliraqi/centered-cocircular-central-configurations-seven-bodies/actions/workflows/verify.yml)

![The regular heptagon, the key bounds of the proof, and how each step is checked](docs/overview.svg)

**Theorem (computer-assisted).** The only centered co-circular central configuration of seven positive
Newtonian masses is the regular heptagon with equal masses, up to rotation, reflection and relabelling.

**Paper:** [`paper/seven_bodies.pdf`](paper/seven_bodies.pdf) ([LaTeX source](paper/seven_bodies.tex))

Status: awaiting human review. Not refereed. Only parts of the argument are formalised in Lean (see below).

**Related work.** A manuscript by Chih-Yao Wu dated October 2026
([hexagon:2610.00526v1](https://hexagonmath.org/2610.00526v1), not yet refereed) states the result for every `n ≥ 3` by an
analytic argument. If it is correct, the theorem here is the case `n = 7` of it, and this work does not claim to be first.
The computer-assisted proof in this repository does not rely on it.

## Latest verification results

From the `Full verification` run on GitHub Actions of 25 December 2026, in which all checks passed:

| Check | Result |
|---|---|
| Subdivision tree | 54,949 leaves tile the root box exactly (54,948 splits) |
| Domain leaves | 8,616 checked, 0 failures |
| Certificate leaves (second checker, exact rationals) | 45,689 / 45,689, 0 failures, smallest exact margin 1.977e-9 |
| Boxes kept near the heptagon | 644, all within 6.23e-4 rad of the regular heptagon |
| Krawczyk test | unique zero (worst ratio 0.883 < 1), masses within 0.00414 of 1/7 |
| Small-mass bound | 0.374211339841 < 3/8 |
| Negative tests | 0 of 1,500 foreign certificates accepted; a removed leaf is detected |
| Lean kernel | arithmetic of all 45,689 certificates checked in 115 files, no axioms |

The Lean kernel check of the certificates covers their integer arithmetic. The coefficients are computed by the Python
program, so it does not show that the inequalities bound each box.

## Verified by Lean on GitHub

The `Lean check` workflow builds `lean/` with Lean 4.37.1, with no `sorry` and no `native_decide`. The theorems
use only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`):

| Lean theorem | What is verified |
|---|---|
| `small_mass` | `f < 3/8` when one mass is at most 1/64 (the bounds on `H(θ*)` are taken as given) |
| `masses_large` | every mass exceeds 1/64, given the variational hypotheses |
| `subthreshold` | the algebraic step of Wang's threshold lemma |
| `certificate_sound`, `check_sound` | the certificate test is sound |
| `covered`, `main_conditional` | the bisection tree covers the root box; final assembly |
| `gap_lower` | neighbouring gaps within a factor 15 bound every gap from below |

The trigonometric bounds, the variational lemma and the Krawczyk test enter these theorems as hypotheses. They are
checked by the Python programs, not by Lean. Details: [`lean/README.md`](lean/README.md).

## How the proof works

1. For fixed angles the equations are linear in the masses.
2. Wang's criterion and an exact rational bound give every mass > 1/64 (total mass 1).
3. Hence every angular gap is larger than 2.6e-4 rad.
4. The whole remaining angle space is excluded, except a tiny neighbourhood of the regular heptagon.
5. A Krawczyk test shows that the neighbourhood contains only the regular heptagon with equal masses.

## Contents

| Path | What it is |
|---|---|
| `paper/seven_bodies.tex` | the paper (compile with `pdflatex`, twice) |
| `code/cert2.py`, `code/cert.py` | exclusion on the angle space; writes the tree and all certificates (python-flint/Arb) |
| `code/krawczyk.py`, `code/kmass2.py` | mass enclosure and Krawczyk test near the regular heptagon |
| `code/verify.py` | second checker: `mpmath` intervals and exact rationals, no python-flint or SciPy |
| `code/negative_tests.py` | checks that the second checker rejects wrong certificates and an incomplete tree |
| `docs/overview.svg` | one-page picture of the argument and of what is checked |
| `paper/seven_bodies.pdf` | the compiled paper |
| `lean/` | the Lean 4 check |
| `ci/verify_all.sh` | runs every computation and checks every certificate's arithmetic in Lean |

This version replaces an earlier draft whose interval bounds were wrong for some boxes. Please do not rely on
earlier files in the history of this repository.

## Reproduce

Python 3.12.

```
pip install -r requirements.txt
cd code
python3 cert2.py 270 1.2e-4     # repeat until it prints "stack 0"
python3 kmass2.py               # PASS at r_theta = 0.0009
python3 verify.py tree
python3 verify.py domain
python3 verify.py cert 280      # repeat until all certificate leaves are verified
python3 verify.py sample
python3 verify.py final
python3 negative_tests.py
cd ../lean && lake build         # the Lean theorems (the toolchain is pinned in lean-toolchain)
```

The `Full verification` workflow runs `ci/verify_all.sh`, which also lets the Lean kernel check every certificate.

Expected: 54,949 leaves; 8,616 domain leaves and 45,689 certificate leaves with 0 failures; 644 kept boxes;
Krawczyk `UNIQUE ZERO`; small-mass bound 0.374211339841 < 3/8. Exact counts may differ slightly with other
library versions; what matters is that every check passes. The state files are Python pickles: only load files
that you generated yourself.

## Contributions and use of AI

Mustafa Tawfiq initiated and directed the project and proposed the staged strategy. The greater part of the
achievement (the proof, the code, the verification, the text and most suggestions) is due to **Claude**, an AI
system by Anthropic (Claude Sonnet 5.5 and 5.6), and the author credits it accordingly. An AI system cannot be
listed as an author or take responsibility; the author takes responsibility for the content.

The variational criterion used here is due to Z. Wang (J. Differential Equations 361 (2023), 376–390; arXiv:2211.14820), building on Cors, Hall and Roberts.
