"""Separated seventh-row theorem and a literal exact local seventh row."""
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
from runpy import run_path

from sympy import Matrix, Poly, Rational as Q, interpolate, sqrt, symbols

with redirect_stdout(StringIO()):
    base = run_path(str(Path(__file__).resolve().parent.parent /
                        "dirk14-degree-six-independent-grade-eight-head/replay.py"))
t, w = base["t"], symbols("w")
s = sqrt(241)
F = base["F"]
J, put, ev, vec = (base[k] for k in ("J", "put", "ev", "vec"))
X, H, U = (list(base[k]) for k in ("X", "H", "U"))
x, h = ([F.to_sympy(v) for v in c] for c in (X, H))
R = [base[k] for k in ("R0", "R1", "R2")]
T = [0, 0, 1] + [base[k] for k in ("T3", "T4", "T5")]
mu = base["mu"]
K5 = lambda p: base["K"](p) + Poly(p, t).nth(5) * T[5]
L = [interpolate([(a, a**j*b) for a, b in zip(x, h)], t).expand() for j in range(3)]
cards = [interpolate([(a, Q(int(i == k))) for k, a in enumerate(x)], t)
         for i in range(6)]
assert all(put(p.subs(t, a)) == put(Q(int(i == k)))
           for i, p in enumerate(cards) for k, a in enumerate(x))
ell = [p.subs(t, w) for p in L]
aa = [(K5(p) - R[j]).subs(t, w) for j, p in enumerate(L)]
bb = [Poly(p, t).nth(5) - (F.to_sympy(mu) if j == 2 else 0)
      for j, p in enumerate(L)]
cc = [J(p, w) for p in L]
ww = [1, w, w*w]

def det(a, b, c):
    return Matrix.hstack(Matrix(a), Matrix(b), Matrix(c)).det()

def exact_zero(p):
    return Poly(p, w, extension=s).is_zero

D2 = w*(s-11)*(w-1)*(w-2)*(w-3)*(w-Q(3,2))*(w-4)/1000
assert exact_zero(det(aa, bb, cc))
assert exact_zero(det(ww, bb, cc) - det(aa, bb, ell))
assert exact_zero(-det(ww, bb, ell) - D2)
assert 11**2 < 241
print("Exact original three-mark determinant: constant and linear terms zero; quadratic term has precisely the six old clock roots.")

pivot_poly = w*w + (-449+25*s)*w/18 + (158-10*s)/3
pivot = aa[0]*bb[1] - aa[1]*bb[0]
assert exact_zero(pivot - (-7*s-107)*pivot_poly/500)

z = Q(5,2)
assert z not in x
v = put(z)
a0, a1, a2 = [put(a.subs(w, z)) for a in aa]
b0, b1, b2 = list(map(put, bb))
c0, c1, c2 = [put(a.subs(w, z)) for a in cc]
den = a0*b1 - a1*b0
assert den != F.zero and put(D2.subs(w, z)) != F.zero
hz, uz = (-c0*b1+c1*b0)/den, (-a0*c1+a1*c0)/den
assert hz != F.zero and uz != F.zero
assert a2*hz+b2*uz+c2 == F.zero

def first_six_taps(z, height, surplus):
    return [put(J(p, z))+height*put(K5(p).subs(t, z))+surplus*put(Poly(p, t).nth(5))
            for p in cards]

row = first_six_taps(z, hz, uz) + [F.zero]
A = [ar + [F.zero] for ar in base["A"]] + [row]
X.append(v)
H.append(hz)
U.append(uz)

def assert_low_reads(A, X, H, U):
    def read(inp):
        return [sum((c*y for c, y in zip(ar, inp)), F.zero) for ar in A]
    assert all(a == F.zero for i, ar in enumerate(A) for a in ar[i+1:])
    count = 0
    for j, flag in enumerate(T):
        actual = read([x**j for x in X])
        goal = [x**(j+1)/(j+1)+a*ev(vec(flag), x)+(u if j == 5 else F.zero)
                for x, a, u in zip(X, H, U)]
        assert actual == goal
        count += len(X)
    for j, flag in enumerate(R):
        actual = read([x**j*a for x, a in zip(X, H)])
        goal = [a*ev(vec(flag), x)+(mu*u if j == 2 else F.zero)
                for x, a, u in zip(X, H, U)]
        assert actual == goal
        count += len(X)
    return count

assert assert_low_reads(A, X, H, U) == 63
assert U[:5] == [F.zero]*5 and U[5] != F.zero and U[6] != F.zero
print("Seven literal distinct rows at 0,1,2,3,3/2,4,5/2: all 63 original scalar/marked reads, actual seventh self zero, both seventh heights live.")
