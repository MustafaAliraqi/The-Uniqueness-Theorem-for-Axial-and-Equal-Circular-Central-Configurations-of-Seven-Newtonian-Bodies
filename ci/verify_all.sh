#!/usr/bin/env bash
# Every computational check of the paper, run from a clean checkout (used by the "Full verification" workflow).
set -euo pipefail
ROOT=$(cd "$(dirname "$0")/.." && pwd)
OUT=$ROOT/ci/out; mkdir -p "$OUT"
note() { echo "$1" | tee -a "$OUT/results.txt"; echo "::notice::$1"; }

pip install -q -r "$ROOT/requirements.txt"
cd "$ROOT/code"
python3 cert2.py 100000 1.2e-4 | tee "$OUT/cert2.log"
grep -q "| stack 0 |" "$OUT/cert2.log"
note "exclusion: $(tail -1 "$OUT/cert2.log")"
python3 kmass2.py | tee "$OUT/kmass2.log"
grep -q "r_theta=0.0009 .*PASS" "$OUT/kmass2.log"
python3 verify.py tree   | tee "$OUT/tree.log";   grep -q "^TREE OK" "$OUT/tree.log"
python3 verify.py domain | tee "$OUT/domain.log"; grep -q "failures: 0" "$OUT/domain.log"
python3 verify.py cert 100000 | tee "$OUT/cert.log"
python3 - "$OUT/cert.log" <<'PY'
import re, sys
m = re.search(r"verified: (\d+) / (\d+) \| failures: (\d+)", open(sys.argv[1]).read())
sys.exit(0 if m and m[1] == m[2] and m[3] == "0" else 1)
PY
python3 verify.py sample | tee "$OUT/sample.log"; grep -q ", 0 violations" "$OUT/sample.log"
python3 negative_tests.py | tee "$OUT/negative.log"; grep -q "^NEGATIVE TESTS OK" "$OUT/negative.log"
python3 verify.py final  | tee "$OUT/final.log"
grep -q "UNIQUE ZERO" "$OUT/final.log"; grep -q "< 3/8 : True" "$OUT/final.log"; grep -q "GMIN: True" "$OUT/final.log"
note "$(cat "$OUT/tree.log") ; $(cat "$OUT/domain.log")"
note "$(tail -1 "$OUT/cert.log")"
note "$(grep -E "foreign|removed" "$OUT/negative.log" | tr '\n' ' ')"
note "$(grep -E "survivors|Krawczyk|small-mass" "$OUT/final.log" | tr '\n' ' ')"

# Lean kernel check of the arithmetic of every certificate
python3 "$ROOT/ci/export_lean.py" "$ROOT/lean/Certs" 400 | tee "$OUT/export.log"
curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none
export PATH="$HOME/.elan/bin:$PATH"
cd "$ROOT/lean"
lake build
ls Certs/Part*.lean | xargs -P "$(nproc)" -I{} sh -c 'lake env lean {} > {}.log 2>&1 || echo {} >> Certs/FAILED'
if [ -e Certs/FAILED ]; then cat Certs/FAILED; head -20 "$(head -1 Certs/FAILED).log"; exit 1; fi
files=$(ls Certs/Part*.lean | wc -l)
clean=$(grep -l "does not depend on any axioms" Certs/*.log | wc -l)
total=$(awk '/^[0-9]+$/{s+=$1} END{print s}' Certs/*.log)
[ "$files" -eq "$clean" ]
grep -q "exported $total certificates" "$OUT/export.log"
note "Lean kernel: $total certificates checked in $files files, no axioms"

# the paper
sudo apt-get update -qq
sudo apt-get install -y -qq texlive-latex-recommended texlive-latex-extra texlive-fonts-recommended lmodern > /dev/null
cd "$ROOT/paper"
pdflatex -interaction=nonstopmode -halt-on-error seven_bodies.tex > "$OUT/latex.log"
pdflatex -interaction=nonstopmode -halt-on-error seven_bodies.tex > "$OUT/latex.log"
cp seven_bodies.pdf "$OUT/"
xz -T0 -c "$ROOT/code/cert2_state.pkl" > "$OUT/certificates.pkl.xz"
note "ALL CHECKS PASSED"
{ echo "## Verification results"; echo '```'; cat "$OUT/results.txt"; echo '```'; } >> "${GITHUB_STEP_SUMMARY:-/dev/null}"
