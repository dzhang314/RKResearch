"""Guarded outward test of the real disjoint live-D1 quadratic cofactor."""
from pathlib import Path
from runpy import run_path
import sys

old = Path(__file__).resolve().parent.parent/"dirk14-moving-old-jacobi-ten"
sys.path.insert(0,str(old))
g = run_path(str(old/"generic.py"))
d = run_path(str(old/"root.py"))
r,O,I,ball,B,sites,ev,inter,mom = (
    d[n] for n in ("r","O","I","Q","B5","sites","ev","inter","mom"))
from poly import add,mul


def solve(matrix,rhs):
    a = [list(row)+[rhs[i]] for i,row in enumerate(matrix)]
    n = len(a)
    for k in range(n):
        pivots = [i for i in range(k,n) if 0 not in a[i][k]]
        assert pivots
        i = pivots[0]
        a[k],a[i] = a[i],a[k]
        pivot = a[k][k]
        a[k] = [v/pivot for v in a[k]]
        for i in range(n):
            if i != k:
                v = a[i][k]
                a[i] = [u-v*w for u,w in zip(a[i],a[k])]
    return [row[-1] for row in a]


def old_delta(r):
    return r**3*(320*r**6-768*r**5-20*r**4+1561*r**3-1687*r**2+693*r-98)/(
        2688*(5*r*r-5*r+1))


def literal(i):
    c,A = g["c"],g["A"]
    return g["dot"](A[i],g["cp"](c,6))-c[i]**7/7


assert literal(5) == g["I"]/2688 and literal(7) == old_delta(g["r"])
Id = inter(sites, [I/2688,O,old_delta(r),O,O])
matrix = [[mom(B,k+j) for k in range(7)] for j in range(3)]
matrix += [[mom(B,k+j+1)/(k+1) for k in range(7)] for j in range(2)]
# Live original 5-by-5 pivot on degrees zero through four.
solve([row[:5] for row in matrix], [O]*5)
basis = []
for col in (5,6):
    a = solve([row[1:5] for row in matrix[:4]], [-row[col] for row in matrix[:4]])
    p = [O]+a+[I if k==col else O for k in (5,6)]
    assert all(0 in sum((u*v for u,v in zip(row,p)),O) for row in matrix)
    basis.append(p)
p,q = basis


def euclid_remainder(a,b):
    a = list(a)
    assert 0 not in b[-1]
    while len(a) >= len(b):
        off = len(a)-len(b)
        v = a[-1]/b[-1]
        for i in range(len(b)-1):
            a[i+off] -= v*b[i]
        a.pop()  # the exact leading cancellation in polynomial division
    return a


a,b = q[1:],p[1:-1]  # divide both by X; p has exact zero sixth coefficient
for degree in (3,2,1,0):
    a,b = b,euclid_remainder(a,b)
    assert len(b)==degree+1 and 0 not in b[-1]
print("The old map has rank five on P6; the two exact kernel basis polynomials are coprime after removing the old zero site.")

e2 = mom(mul(B,p),3)
e1 = mom(mul(B,p),4)-mom(mul(B,q),3)
assert ball("5.91e-9") < e2 < ball("5.93e-9")
xi = -e1/e2
assert ball(".24745") < xi < ball(".24746")
assert all(0 not in xi-beta for beta in sites)
print("The true degree-thirteen p1*B*X^3 moment is strictly nonzero; the quadratic has to be X*(X-xi), xi in (.24745,.24746).")

QId = mul([O,-xi,I],Id)
gram = [[mom(B,i+j) for i in range(5)] for j in range(5)]
P = solve(gram, [-mom(QId,j) for j in range(5)])
S = add(mul(B,P),QId)
# The factor X in B and Q makes the old-origin correction row zero
# after testing by X, without ever dividing by Q at that site.
assert S[0] == O
residue = ev(S,xi)
assert ball("-2.93e-5") < residue < ball("-2.92e-5")
C = [O]*(len(S)-1)
for i in range(len(C)-1,-1,-1):
    C[i] = S[i+1]+(xi*C[i+1] if i+1<len(C) else O)
theta = mom(C,0)/residue


def U(p,z):
    return sum((p[k]*sum((z**j*mom(B,k-1-j) for j in range(k)),O)
                for k in range(1,len(p))),O)


gap = ev(p,xi)*(ev(B,xi)*theta-U(B,xi))-U(p,xi)
assert ball("-1.846e-5") < gap < ball("-1.845e-5")
print("The genuine X correction fixes the Cauchy read; the live high kernel requires a quantity in (-1.846,-1.845)e-5 to vanish.")
