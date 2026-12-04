from fractions import Fraction as F
from itertools import combinations, permutations
from math import comb, isqrt
import sys


def factor(a,b,c):
    return a**3*b**3*c**2*(a-b)*(a-c)*(b-c)*(a*a*b+a*a*c+a*b*b-4*a*b*c+b*b*c)


def expanded(A):
    a,b,c = A
    return a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0])


def gaussian_elim(A,p):
    A = [list(r) for r in A]
    out = 1
    for j in range(3):
        i = next((k for k in range(j,3) if A[k][j]%p),None)
        if i is None:
            return 0
        if i!=j:
            A[i],A[j] = A[j],A[i]
            out = -out
        q = A[j][j]%p
        out = out*q%p
        for k in range(j+1,3):
            r = A[k][j]*pow(q,-1,p)%p
            A[k] = [(x-r*y)%p for x,y in zip(A[k],A[j])]
    return out%p


def symbolic_checks(poly):
    import sympy as s
    x,a,b,c = s.symbols("x a b c")
    assert s.expand(s.legendre(7,1-2*x)-sum(k*x**i for i,k in enumerate(poly)))==0
    form = x*(x-a)*(x-b)
    j,k = s.integrate(form,x),s.integrate(x*form,x)
    A = s.Matrix([[j.subs(x,z),z*j.subs(x,z),k.subs(x,z)] for z in (a,b,c)])
    assert s.simplify(A.det()-factor(a,b,c)/1440) == 0


def rational_checks():
    t = (-4,-1,1,2,7)
    for a,b,c in permutations(t,3):
        J = lambda z,n: sum(F(q*z**(i+n+2),i+n+2) for i,q in enumerate((a*b,-a-b,1)))
        assert expanded([[J(z,0),z*J(z,0),J(z,1)] for z in (a,b,c)]) == F(factor(a,b,c),1440)


def residues(mode):
    poly = [(-1)**j*comb(7,j)*comb(7+j,j) for j in range(8)]
    assert poly == [1,-56,756,-4200,11550,-16632,12012,-3432]
    if mode=="standard":
        p, expected = 643, [69,101,265,322,379,543,575]
        symbolic_checks(poly)
    else:
        p, expected = 673, [122,129,309,337,365,545,552]
        rational_checks()
    assert all(p%d for d in range(2,isqrt(p)+1))
    assert poly[-1]%p and all(d%p for d in (2,3,4,5,1440))
    ev = lambda row,z: sum(v*pow(z,j,p) for j,v in enumerate(row))%p
    nodes = [z for z in range(p) if ev(poly,z)==0]
    assert nodes == expected and len(nodes)==7 and 0 not in nodes
    derivative = [j*poly[j] for j in range(1,len(poly))]
    assert all(ev(derivative,z) for z in nodes)
    total = 0
    for a,b in combinations(nodes,2):
        for c in nodes:
            if c in (a,b): continue
            def primitive(z,n):
                # coefficient integration of x^(n+1)*(x-a)*(x-b).
                return sum(v*pow(z,i+n+2,p)*pow(i+n+2,-1,p)
                           for i,v in enumerate((a*b,-a-b,1)))%p
            M = [[primitive(z,0),z*primitive(z,0)%p,primitive(z,1)] for z in (a,b,c)]
            value = gaussian_elim(M,p) if mode=="standard" else expanded(M)%p
            assert value != 0
            assert value == factor(a,b,c)*pow(1440,-1,p)%p
            total += 1
    assert total == 105


if __name__ == "__main__":
    mode, = sys.argv[1:]
    assert mode in ("standard","direct")
    residues(mode)
    print("fixed Gaussian primitive matrix: all 105 anchored third-witness roles are nonzero")
