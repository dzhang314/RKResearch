"""Verify rank certificates for the fixed sixteen-row continuation veto."""
from pathlib import Path
from os import environ
from hashlib import sha256
import runpy

research = Path(environ.get("RK_RESEARCH_DIR", Path(__file__).resolve().parents[1]))
src = research / "erk12-child4-saved-width16-beta2" / "verify.py"
assert sha256(src.read_bytes()).hexdigest() == "e41b2dd9e25fdcb896f0d2569b28e18fd94b0e2cda0d3077b3bba5bb4bfb6af5"
data = runpy.run_path(str(src))
P, A16, weights, SC, A0, F0, B2, arb = (
    data[name] for name in ("P", "A16", "weights", "SC", "A0", "F0", "B2", "arb")
)

# Fixed-prefix obstruction. These determinants use a certified box, not
# point values. Tree rows are sorted in order, then lexicographically.
from flint import arb_mat
FG,_=P.engine(A16)
def det_rows(k,ids,cols,augment=False):
    T=[t for C in P.layers[:k]for t in sorted(C)]
    W=[FG(t)+([P.beta(P.size(t)-1,1)]if augment else [])for t in T]
    return arb_mat([[W[j][i]for i in cols]for j in ids]).det()
D8=det_rows(8,[0,1,3,7,16,36,2,84,199,132,37,4,104,169,188,73],
                 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,15,16],True)
D9=det_rows(9,[0,1,3,7,16,36,2,84,199,485,4,314,132,410,247,104],list(range(16)))
assert not D8.contains(0) and not D9.contains(0)
assert not weights[-1][-1].contains(0)
assert SC[10].contains(1) and (sum(A16[-1],F0)-1).contains(0)
assert weights[-1][10].contains(0) # exact clearing is in the analytic construction
assert abs(B2[10])>arb('1e-5') and abs(B2[15])>arb('1e-5')
print('grade-eight augmented / grade-nine native determinant enclosures',D8.str(14),D9.str(14))
print('fixed-width16 arbitrary three-row veto (via leaf projection identities)')
