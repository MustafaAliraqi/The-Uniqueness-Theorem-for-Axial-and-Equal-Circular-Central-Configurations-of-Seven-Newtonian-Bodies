"""Write every certificate of code/cert2_state.pkl as integer data for the Lean kernel check.

usage (from the code/ directory):  python3 ../ci/export_lean.py OUTDIR [per_file] [max_certificates]
Each inequality that gets a non-zero multiplier is scaled exactly (doubles are dyadic rationals)
to integers; the scaling does not change whether the certificate inequality holds."""
import os, pickle, sys
import numpy as np
sys.path.insert(0, os.getcwd())
import cert

out = sys.argv[1]
per = int(sys.argv[2]) if len(sys.argv) > 2 else 400
limit = int(sys.argv[3]) if len(sys.argv) > 3 else 10 ** 9
os.makedirs(out, exist_ok=True)
st = pickle.load(open("cert2_state.pkl", "rb"))
leaves = [l for l in st["leaves"] if l[0] == "C"][:limit]


def ints(values):
    pairs = [float(v).as_integer_ratio() for v in values]
    den = max(d for _, d in pairs)          # all denominators are powers of two
    return [n * (den // d) for n, d in pairs]


def lit(n):
    return str(n) if n >= 0 else "(%d)" % n


parts = 0
for start in range(0, len(leaves), per):
    certs = []
    for _, lo, hi, y in leaves[start:start + per]:
        A, b = cert.build_rows(lo, hi)
        used = [i for i in range(len(y)) if y[i] > 0]
        scaled = ints([x for i in used for x in list(A[i]) + [b[i]]])
        ys = ints([y[i] for i in used])
        rows = ["⟨%s,%s⟩" % (",".join(lit(v) for v in scaled[8 * k:8 * k + 8]), lit(ys[k]))
                for k in range(len(used))]
        certs.append("[" + ",".join(rows) + "]")
    with open(os.path.join(out, "Part%03d.lean" % parts), "w") as f:
        f.write("import CC7.CertCheck\nopen CC7\nset_option maxRecDepth 1000000\n\n")
        f.write("def certs : List (List IRow) := [\n%s\n]\n\n" % ",\n".join(certs))
        f.write("theorem all_checked : certs.all check = true := by decide +kernel\n\n")
        f.write("#eval certs.length\n#print axioms all_checked\n")
    parts += 1
print("exported %d certificates into %d files" % (len(leaves), parts))
