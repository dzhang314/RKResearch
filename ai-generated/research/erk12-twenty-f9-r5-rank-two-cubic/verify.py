"""Exact early-cubic/quartic incompatibility in the actual rank-two R5 chart."""
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
from runpy import run_path
import sympy as S

sibling = Path(__file__).resolve().parent.parent / "erk12-twenty-f9-r5-nonmean-rk4"
source = sibling / "finite.py"
assert sha256(source.read_bytes()).hexdigest() == "2da3610670169bfcd44932711bb81f7c6a3c6e2934730cbb50e79894439b5225"
f = run_path(str(source))
F,V,A,D,P,_ = f["polys"]()
l,t,Y = (f[k] for k in ("l","t","Y"))
p,a,b = 137,27,5
assert int(P.LC()) % p and int(P.eval(a)) % p == 0
assert int(P.diff().eval(a)) % p
red = lambda q: S.Poly(q.as_expr().subs(l,a),t,modulus=p)
F0,V0 = red(F),red(V)
assert (F0.degree(),V0.degree()) == (3,16)
assert F0.gcd(V0) == S.Poly(t-b,t,modulus=p)
G = f["G"]
assert all(S.Poly(G(Y)*132,Y,modulus=p).eval(x) % p for x in (a,b))
assert len({0,1,a,b}) == 4 and all((2*x-1)%p for x in (a,b))

# Compute (2) once by a direct primitive, then independently by exact expansion.
R = lambda x: Q(66*x**4-132*x**3+84*x*x-18*x+1,132)
J = lambda x: Q(x**5,5)-Q((1+a)*x**4,4)+Q(a*x**3,3)
extra = R(a)*J(b)-R(b)*J(a)
assert S.expand(f["I"](Y*Y*(Y-1)*(Y-a),t)) == t**5/5-(1+a)*t**4/4+a*t**3/3
Jt = t**5/5-S.Rational(1+a,4)*t**4+S.Rational(a,3)*t**3
D1,T1 = S.Poly(f["R"](S.Integer(a))*Jt-f["R"](t)*J(a),t,domain=S.QQ).clear_denoms()
assert int(D1)%p
H0 = S.Poly(T1.as_expr(),t,modulus=p)
assert int(H0.eval(b))%p == (int(D1)*extra.numerator*pow(extra.denominator,-1,p))%p
assert extra.denominator%p and extra.numerator*pow(extra.denominator,-1,p)%p == 28
assert F0.gcd(V0).gcd(H0).degree() == 0
print("true V3 full-rank contradiction; residue place (p,l,t)=(137,27,5), extra=28")
