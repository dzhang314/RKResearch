"""Exact profile arithmetic and 7-node Lobatto coprimality; no tree enumeration."""
import ast
from hashlib import sha256
from pathlib import Path
import sys
import sympy as s

if not __debug__:
    raise RuntimeError("Assertions are required")
if len(sys.argv) != 3:
    raise SystemExit("usage: python3 verify.py FIRST_DEPARTURE_VERIFY RANK_58_VERIFY_LOG")
source, trace = (Path(name).read_bytes() for name in sys.argv[1:])
assert sha256(source).hexdigest() == "092571250ab742fd49d158cebaffd89e69beb6fc1dfaff92190da9b8a1801e4f"
assert sha256(trace).hexdigest() == "5444a34409eae12a505e68bfcb34d63ed5448e70d55db8a5998a634b371906a4"

# Parse only the verified literal coefficient data, not any verifier code.
node = next(st for st in ast.parse(source.decode()).body if isinstance(st, ast.For))
head_rows = list(ast.literal_eval(node.iter.args[0]))
witness_trace = trace.decode().split("D=0 witness:", 1)[1]
extension = [next(line.split(":", 1)[1] for line in witness_trace.splitlines()
                  if line.startswith(f"stage {i}:")) for i in (10, 11)]
rows = [""] + head_rows + extension
T = s.zeros(11)
for i, row in enumerate(rows):
    if i:
        coeff = list(map(s.Rational, row.split()))
        assert len(coeff) == i
        T[i, :i] = s.Matrix([coeff])
x = T*s.ones(11, 1)
X = s.diag(*x)
d = T*x - X*x/2
e = T*X*x - X**2*x/3
z = T*e
t = s.symbols("t")
P = -30+(586*t-1220*t**2+815*t**3)/3
rel = z-X*e/2
raw = [i+1 for i in range(11) if d[i] or rel[i]]
active = [i+1 for i in range(11) if not d[i] and e[i] == P.subs(t, x[i])]
assert raw == [2, 5, 7] and active == [3, 4, 6]
assert [x[i-1] for i in (1,8,9,10,11)] == list(map(s.Rational, ["0","1","1/2","1/4","2/5"]))
print("Paid support comparison: forced raw rows",raw,"possible early adjoint rows",active)

# Coefficient-only verification of the positive-weight monic degree-five line.
J = s.Poly((2*t-1)*(33*(2*t-1)**4-30*(2*t-1)**2+5), t)
assert J.all_coeffs() == [1056,-2640,2400,-960,160,-8]
for k in range(5):
    assert sum(c*(s.Rational(1,j+k+2)-s.Rational(1,j+k+3))
               for (j,),c in J.terms()) == 0
J2 = s.Poly(J.as_expr().subs(t,2*t),t)
j1 = s.Poly(J,t,modulus=5)
j2 = s.Poly(J2,t,modulus=5)
assert j1.degree() == j2.degree() == 5
assert j1 == s.Poly(t**5+2,t,modulus=5)
assert j2 == s.Poly(2*t**5+2,t,modulus=5)
assert j1+2*j2 == s.Poly(1,t,modulus=5)
print("Degree-five Lobatto hull: five exact moments; coprime to its doubled-argument polynomial mod 5")
