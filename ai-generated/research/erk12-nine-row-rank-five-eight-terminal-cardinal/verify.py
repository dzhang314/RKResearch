"""Exact terminal-minor replay from pinned coefficients, without tree recursion."""
import ast
from hashlib import sha256
from pathlib import Path
import sys
import sympy as s

if not __debug__:
    raise RuntimeError("Assertions are required")
if len(sys.argv) != 3:
    raise SystemExit("usage: python3 verify.py FIRST_DEPARTURE_VERIFY RANK_58_VERIFY_LOG")
head_source, log = (Path(p).read_bytes() for p in sys.argv[1:])
assert sha256(head_source).hexdigest() == "092571250ab742fd49d158cebaffd89e69beb6fc1dfaff92190da9b8a1801e4f"
assert sha256(log).hexdigest() == "5444a34409eae12a505e68bfcb34d63ed5448e70d55db8a5998a634b371906a4"
loop = next(n for n in ast.parse(head_source.decode()).body if isinstance(n, ast.For))
head = list(ast.literal_eval(loop.iter.args[0]))
tail = log.decode().split("D=0 witness:", 1)[1]
rows = [""] + head + [next(l.split(":", 1)[1] for l in tail.splitlines()
                            if l.startswith(f"stage {i}:")) for i in (10, 11)]
T = s.zeros(11)
Q = s.Rational
for i, row in enumerate(rows):
    r = list(map(Q, row.split()))
    assert len(r) == i
    if r:
        T[i, :i] = s.Matrix([r])
x = T*s.ones(11, 1)
X = s.diag(*x)
d = T*x-X*x/2
e = T*X*x-X**2*x/3
z = T*e
w = T*X**2*e
R = T*X**4*x - (X**5*x/6 - 61*d/270 +
    (Q(4,3)*s.eye(11)-6*X/5+5*X**2/4-X**3)*e-11*z/10+3*w/2)
assert [x[i-1] for i in range(8,12)] == list(map(Q, ["1","1/2","1/4","2/5"]))
assert all(d[i] == e[i] == z[i] == 0 for i in range(7,11))
assert w[7] == R[7] == R[8] == 0 and w[8] == -Q(1,1728)
assert R[9] == -Q(3,8192) and R[10] == -Q(17161,16000000)
assert T[10,9] == 1
print("Actual rows 8–11: clocks",list(x[7:11,0]),"w",list(w[7:11,0]),"R",list(R[7:11,0]))

t = s.symbols("t")
J = (2*t-1)*(33*(2*t-1)**4-30*(2*t-1)**2+5)
assert s.expand(s.diff(t**6*(1-t)**6,t,5)+90*t*(1-t)*J)==0
p = t*J
mat = s.Matrix([[p.subs(t,t*x[i]), w[i], R[i]] for i in range(8,11)])
det = s.Poly(mat.det().expand(),t)
assert det.nth(0) == 0
F = s.Poly(s.cancel(5**6*det.as_expr()/t),t,domain=s.QQ)
def mod5(value):
    a,b = map(int,s.fraction(value))
    assert b%5 != 0
    return a*pow(b,-1,5)%5
assert mod5(w[8])==3 and mod5(w[9])==2 and mod5(R[9])==1
assert mod5(5**6*R[10])==1 and mod5(5**6*w[10])==0
Fm = s.Poly(sum(mod5(a)*t**j for (j,),a in F.terms()),t,modulus=5)
Jm = s.Poly(J,t,modulus=5)
assert F.degree()==Fm.degree()==Jm.degree()==5
assert Fm==s.Poly(2*t**5+3,t,modulus=5)
assert Jm==s.Poly(t**5+2,t,modulus=5)
assert (Fm-2*Jm).degree()==0 and not (Fm-2*Jm).is_zero
print("Terminal cardinal Rodrigues identity verified; after 5^6/t, all coefficient 5-denominators clear")
print("Modulo 5:",Jm.as_expr(),",",Fm.as_expr(),"; both full degree five and coprime")
