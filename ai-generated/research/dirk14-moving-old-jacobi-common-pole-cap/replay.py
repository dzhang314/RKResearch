"""Outward old-only residue obstruction for the published exact old bank."""
from pathlib import Path
from runpy import run_path
import sys

old = Path(__file__).resolve().parent.parent/"dirk14-moving-old-jacobi-ten"
sys.path.insert(0, str(old))
g = run_path(str(old/"generic.py"))
d = run_path(str(old/"root.py"))
r, O, I, Q, B, sites, ev, inter, mom = (
    d[n] for n in ("r", "O", "I", "Q", "B5", "sites", "ev", "inter", "mom"))


def solve(matrix, rhs):
    a = [list(row)+[x] for row,x in zip(matrix,rhs)]
    n = len(a)
    for k in range(n):
        pivots = [i for i in range(k,n) if 0 not in a[i][k]]
        assert pivots
        j = pivots[0]
        a[k],a[j] = a[j],a[k]
        pivot = a[k][k]
        a[k] = [x/pivot for x in a[k]]
        for i in range(n):
            if i != k:
                x = a[i][k]
                a[i] = [u-x*v for u,v in zip(a[i],a[k])]
    return [row[-1] for row in a]


def old_delta(r):
    return r**3*(320*r**6-768*r**5-20*r**4+1561*r**3-1687*r**2+693*r-98)/(
        2688*(5*r*r-5*r+1))


def literal_defect(i):
    return g["dot"](g["A"][i], g["cp"](g["c"],6))-g["c"][i]**7/7


assert literal_defect(5) == g["I"]/2688
assert literal_defect(7) == old_delta(g["r"])
old_marker = inter(sites, [I/2688,O,old_delta(r),O,O])
mat = [[mom(B,i+j+1) for i in range(4)]+[mom(old_marker,j+1)] for j in range(5)]
orient = solve(mat, [-mom(old_marker,j+2) for j in range(5)])
xi = -orient[-1]
assert Q(".7967") < xi < Q(".7968")
assert all(0 not in xi-beta for beta in sites)
print("The five original marker equations have live pivots and force a nonconstant cofactor with pole in (.7967,.7968).")

matrix = [[mom(B,k+j) for k in range(1,7)] for j in range(3)]
matrix += [[mom(B,k+j+1)/(k+1) for k in range(1,7)] for j in range(2)]
basis = []
for col in (4,5):
    sol = solve([row[:4] for row in matrix[:4]], [-row[col] for row in matrix[:4]])
    p = [O]+sol+[I if k == col else O for k in (4,5)]
    assert all(0 in sum((a*b for a,b in zip(row,p[1:])),O) for row in matrix)
    basis.append(p)


def divided_integral(p,z):
    # Integral of B(t)*(p(t)-p(z))/(t-z), using the exact monomial quotient.
    return sum((p[k]*sum((z**j*mom(B,k-1-j) for j in range(k)),O)
                for k in range(1,len(p))),O)


p1,p2 = basis
p1xi,p2xi = ev(p1,xi),ev(p2,xi)
assert Q("-.0052") < p1xi < Q("-.0051")
det = p1xi*divided_integral(p2,xi)-p2xi*divided_integral(p1,xi)
assert Q("2.58e-9") < det < Q("2.60e-9")
print("The first kernel evaluation excludes a pole-site coincidence; the old-only Cauchy determinant is in (2.58,2.60)e-9.")
