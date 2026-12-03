#!/usr/bin/env python3
"""Degree-preserving residues of the original u-first grade-seven gate."""
from hashlib import sha256
from pathlib import Path
import sys

from flint import fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx, nmod_poly
from sympy import Poly

sys.path.insert(0, str(Path(__file__).resolve().parent.parent /
                       "erk12-nineteen-protected-two-five-nonfixed-pole-u-first-free-marker"))
from replay import exact_markers, y, t


B, G20, _ = exact_markers()
Gs = list(map(int,reversed(Poly(G20,y).all_coeffs())))
scales = [Poly(f,t,y) for f in B]


def receipt(prime):
    gp = nmod_poly(Gs,prime)
    assert gp.degree()==20
    _, factors = gp.factor()
    assert all(m==1 for _,m in factors)
    assert sum(g.degree() for g,m in factors)==20
    receipts = []
    for g,_ in factors:
        mod = fmpz_mod_poly_ctx(prime)(list(map(int,g.coeffs())))
        C = fq_default_ctx(modulus=mod,var="Y",fq_type="FQ_NMOD",check_modulus=False)
        CC = fq_default_poly_ctx(C)
        Y = C.gen()
        X = CC([C.zero(),C.one()])

        def c(a):
            return C(int(a)%prime)

        def pick(f):
            coeff=[C.zero()]*(f.degree(t)+1)
            for (i,j),a in f.terms():
                coeff[i] += c(a)*Y**j
            return CC(coeff)

        u,v = map(pick,scales)
        assert (u.degree(),v.degree())==(5,5)
        h = u.gcd(v)
        assert h.degree()==1
        T = -h[0]/h[1]

        def p(x): return 3*x*x-15*x+20
        def q(x): return x*x-6*x+10
        def W0(x): return -x**3*p(x)/c(12)
        def d5(x): return 132*x**5-330*x**4+300*x**3-120*x*x+20*x-1
        def JF(x): return 132*x**7/c(7)-55*x**6+60*x**5-30*x**4+c(20)*x**3/c(3)-x*x/c(2)

        H = Y*Y+Y-8
        fixed = [C(int(a)%prime) for a in (2,3,4,5,6,7,12,24)]
        fixed += [Y,Y-2,H,p(Y),q(Y),Y*Y-Y-5,Y*11-25]
        assert all(not z.is_zero() for z in fixed)
        sig = (8*Y*Y-10*Y-20)/H
        nu = (8*sig-20)/3
        assert not (sig-5).is_zero()
        A = X*X-sig*X+nu
        elly = -4*Y*(Y*Y-Y-5)/(3*p(Y))
        WY = -Y**4*q(Y)/(6*elly)
        my = 8*elly*d5(T*Y)-2*Y**3*q(Y)*d5(2*T)
        qy = 2*(Y-2)*Y**3*q(Y)
        assert all(not z.is_zero() for z in (T,d5(2*T),my,qy))
        E = 2-qy*d5(2*T)/my

        D = 6*Y**5-57*Y**4+131*Y**3+210*Y*Y-920*Y+600
        N = Y*(Y-10)*(Y-5)*(3*Y*Y-6*Y-2)
        R4 = ((3*Y**3+9*Y**2-32*Y-10)*X**4+(-54*Y**3+18*Y**2+216*Y+60)*X**3
              +(285*Y**3-420*Y**2-490*Y-100)*X**2+(-600*Y**3+1200*Y**2+400*Y)*X
              +440*Y**3-1000*Y**2)
        Wn = X*X*p(Y)*R4
        Wd = 4*(X*D-N)
        Z = 8*(2-E)*(X*D-N)*d5(T*X)+3*(X-E)*X*p(Y)*R4*d5(2*T)
        div = (X-2)*(X-Y)*A
        zq,zr = divmod(Z,div)
        assert Z.degree()==6 and zq.degree()==2 and zr.is_zero()
        # Optional stronger finite-place guard; not needed to divide in the true determinant.
        assert zq.gcd(div*X*Wd).degree()==0

        def base(x): return x**6/c(3)+2*x**4-c(16)*x**3/c(3)-x**7/c(7)
        def ell(x): return 4+2*(sig-10)*(x-2)/(3*(sig-5))
        def sc(x): return 2+2*(sig-4)*(x-2)/(3*(sig-5))
        def K(x): return x**4*q(x)/c(24)
        def U(x,w): return c(4)*(w-W0(x))/c(5)
        def U1(x,w):
            return sc(x)*w-(2*(x**5-w)/c(5)+x**4-c(8)*x**3/c(3)-x**6/c(6))
        def Bmark(x,w): return (sig+2)*U1(x,w)-(nu+2*sig)*U(x,w)

        delta_y = (WY-W0(Y))/(Y*Y*(Y-2)**2)
        assert not delta_y.is_zero()
        ytap = (ell(X)*Wn/c(4)+K(X)*Wd)/delta_y
        Bbase = Bmark(X,CC([]))
        h_x = ((base(X)+Bbase)*Wd + (Bmark(X,Wn)-Bbase)
               +(Y*Y-sig*Y+nu)*ytap)
        h_y = base(Y)+Bmark(Y,WY)
        old_p = [-c(4)/c(3),-c(8)/c(3),-c(16)/c(3),JF(2*T),base(c(2))]
        old_y = [WY,Y*WY,Y*Y*WY,JF(T*Y),h_y]
        both = [col % A for col in (W0(X),X*W0(X),X*X*W0(X),JF(T*X),base(X))]
        rows = [old_p,
                [r[1] if r.degree()>=1 else C.zero() for r in both],
                [r[0] if r.degree()>=0 else C.zero() for r in both],
                old_y]

        def det(mat):
            a=[list(row) for row in mat]
            acc=C.one()
            for j in range(len(a)):
                k=next((k for k in range(j,len(a)) if not a[k][j].is_zero()),None)
                if k is None:
                    return C.zero()
                if k!=j:
                    a[k],a[j]=a[j],a[k]
                    acc=-acc
                z=a[j][j]
                acc*=z
                for i in range(j+1,len(a)):
                    f=a[i][j]/z
                    for l in range(j+1,len(a)):
                        a[i][l]-=f*a[j][l]
            return acc

        cof = [det([row[:j]+row[j+1:] for row in rows])*(-1 if j%2 else 1)
               for j in range(5)]
        row_x = [Wn,X*Wn,X*X*Wn,JF(T*X)*Wd,h_x]
        gate = sum((l*r for l,r in zip(cof,row_x)),CC([]))
        assert zq.gcd(gate).degree()==0
        receipts.append((g.degree(),u.degree(),v.degree(),h.degree(),Z.degree(),zq.degree(),
                         int(cof[-1].norm()),int(E.norm()),int(T.norm())))
    return sorted(receipts)


if __name__ == "__main__":
    expected = {
        23: [(9,5,5,1,6,2,18,8,13),(11,5,5,1,6,2,22,17,22)],
        31: [(3,5,5,1,6,2,4,13,4),(5,5,5,1,6,2,11,10,23),(12,5,5,1,6,2,22,10,16)],
        37: [(8,5,5,1,6,2,3,9,22),(12,5,5,1,6,2,30,11,5)],
    }
    print("G20 ascending coefficient sha256",sha256(",".join(map(str,Gs)).encode()).hexdigest())
    for prime, rows in expected.items():
        out = receipt(prime)
        assert out == rows
        print(prime,out)
