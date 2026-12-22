# Uniqueness of the centered co-circular central configuration of seven Newtonian bodies

Author: **Mustafa Tawfiq**

![Overview of the proof](docs/overview.svg)

**Theorem (computer-assisted).** The only centered co-circular central configuration of seven positive
Newtonian masses is the regular heptagon with equal masses, up to rotation, reflection and relabelling.

Status: awaiting human review. Not refereed, and not formalised in a proof assistant.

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
| `docs/overview.svg` | one-page picture of the argument |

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
```

Expected: 54,949 leaves; 8,616 domain leaves and 45,689 certificate leaves with 0 failures; 644 kept boxes;
Krawczyk `UNIQUE ZERO`; small-mass bound 0.374211339841 < 3/8. Exact counts may differ slightly with other
library versions; what matters is that every check passes. The state files are Python pickles: only load files
that you generated yourself.

## Contributions and use of AI

Mustafa Tawfiq initiated and directed the project and proposed the staged strategy. The greater part of the
achievement (the proof, the code, the verification, the text and most suggestions) is due to **Claude**, an AI
system by Anthropic (Claude Sonnet 5.5 and 5.6), and the author credits it accordingly. An AI system cannot be
listed as an author or take responsibility; the author takes responsibility for the content.

The variational criterion used here is due to Z. Wang (arXiv:2211.14820), building on Cors, Hall and Roberts.
