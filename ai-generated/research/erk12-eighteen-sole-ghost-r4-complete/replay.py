#!/usr/bin/env python3
"""Exact scalar replay for the sole-internal-ghost r4 exit.

The pole gate uses standard Python only. The equal-orbit projection
uses SymPy and python-flint. No floating arithmetic or numerical root
selection is used. --witness emits portable finite-field inputs.
"""
from functools import reduce
from itertools import combinations
from math import prod
import json
import sys
import sympy as sy
from flint import nmod_poly, fq_default_ctx, fq_default_poly_ctx, fmpz_mod_poly_ctx

x, t, a = sy.symbols("x t a")
p = 13
ixs = list(combinations(range(4), 3))


def pole():
    D = [-1, 20, -120, 300, -330, 132]
    packs = [(181, [52, 81, 91, 101, 130], 0, 5, 71),
             (181, [52, 81, 91, 101, 130], 1, 25, 32),
             (181, [52, 81, 91, 101, 130], 2, 50, 167),
             (43, [2, 9, 22, 35, 42], 3, 50, 11)]
    for modulus, roots, d, n, expected in packs:
        assert (D[-1] % modulus) != 0
        assert [z for z in range(modulus)
                if sum(c*z**i for i,c in enumerate(D)) % modulus == 0] == roots
        vals = []
        for rs in combinations([0]+roots, d):
            coef = [1]
            for z in rs:
                temp = [0] * (len(coef)+1)
                for i,c in enumerate(coef):
                    temp[i] -= z*c
                    temp[i+1] += c
                coef = temp
            for u in roots:
                if u in rs:
                    continue
                vals.append(sum(c*(pow(u,i+2,modulus)*pow(i+2,-1,modulus)
                            - pow(u,i+3,modulus)*pow(i+3,-1,modulus))
                                for i,c in enumerate(coef)) % modulus)
        assert len(vals) == n and all(vals) and prod(vals) % modulus == expected
        print(f"pole degree {d}: {n} omitted-root tests, mod {modulus}, product {expected}")


def symbolic_moments(G):
    raw = sy.Poly((t-x)*G,t)
    # 27720 clears all integration indices used, through twelve.
    return [sy.expand(sum(z*(sy.Rational(27720,k+i[0]+2)
                          - sy.Rational(27720,k+i[0]+3))
                          for i,z in raw.terms())) for k in range(6)]


def minors(M):
    H=sy.Matrix(4,3,lambda i,j:M[i+j])
    return [H[list(I),:].det() for I in ixs]


def quad():
    M = symbolic_moments(10*t*t - 12*x*t + 3*x*x)
    ds = [sy.Poly(d,x,domain=sy.ZZ) for d in minors(M)[:2]]
    assert [d.degree() for d in ds] == [9,9]
    ms = [nmod_poly([int(c) for c in reversed(d.all_coeffs())],p) for d in ds]
    assert [m.degree() for m in ms] == [9,9]
    g,u,v = ms[0].xgcd(ms[1])
    assert g == 1 and u*ms[0]+v*ms[1] == 1
    print("quadratic: two exact degree-nine minors, degree-preserving gcd 1 mod 13")
    return {"quadDegrees": [9,9], "quadU": list(map(int,u.coeffs())),
            "quadV": list(map(int,v.coeffs()))}


def cubic():
    G = 10*t**3+10*a*x*t*t-(12*a+12)*x*x*t+(3*a+4)*x**3
    ms = symbolic_moments(G)
    ds = [sy.Poly(d,a,x,domain=sy.ZZ).primitive()[1].as_expr()
          for d in minors(ms)]
    assert [sy.Poly(d,a).degree() for d in ds] == [3,3,3,3]
    rs = [sy.Poly(sy.resultant(ds[0],d,a),x,domain=sy.ZZ).primitive()[1]
          for d in ds[1:]]
    assert [r.degree() for r in rs] == [63,63,63]
    gcd = reduce(sy.gcd,rs).primitive()[1]
    assert gcd.degree()==45
    phi=gcd.exquo(sy.Poly(x**9,x,domain=sy.ZZ)).primitive()[1]
    assert phi.degree()==36 and phi.eval(0)!=0 and int(phi.LC())%p!=0
    coeffs=[int(c) for c in reversed(phi.all_coeffs())]
    fm=nmod_poly(coeffs,p)*pow(int(phi.LC())%p,-1,p)
    assert fm.degree()==36 and fm.gcd(fm.derivative())==1
    fac=fm.factor()[1]
    cert=[]
    assert sorted(z.degree() for z,k in fac)==[2,4,8,22]
    assert prod([z for z,k in fac],start=nmod_poly([1],p))==fm
    for ff,mult in fac:
        assert mult==1
        ffco=[int(c) for c in ff.coeffs()]
        K=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)(ffco), fq_type="FQ_NMOD")
        Q=fq_default_poly_ctx(K)
        xx=K.gen()
        aa=Q.gen()
        gg=[(3*aa+4)*xx**3,-(12*aa+12)*xx**2,10*aa*xx,Q([10])]
        hh=[-xx*gg[0]]+[gg[i-1]-xx*gg[i] for i in range(1,4)]+[gg[3]]
        M=[27720*sum((hh[i]*(K(k+i+2).inverse()-K(k+i+3).inverse())
                            for i in range(5)),Q([])) for k in range(6)]

        def det3(i,j,k):
            a,b,c=M[i:i+3]; d,e,f=M[j:j+3]; g,h,i=M[k:k+3]
            return a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)

        D=[det3(*I) for I in ixs]
        # At least one leading coefficient of A^3 stays nonzero at this
        # residue, making a true A integral at any chosen prime above 13.
        lead_index=next(i for i,m in enumerate(D) if m.degree()==3)
        leading_inv=D[lead_index][3].inverse()
        vec=[Q([1]),Q([]),Q([]),Q([])]
        g=D[0]
        for j in range(1,4):
            g,u,v=g.xgcd(D[j])
            vec=[s*u for s in vec]
            vec[j]=v
        assert g.degree()==1 and g[1]==K(1)
        assert sum((q*d for q,d in zip(vec,D)),Q([]))==g
        al=-g[0]
        m=[m0(al) for m0 in M]
        delta=m[1]**2-m[0]*m[2]
        assert delta
        u=(m[3]*m[0]-m[2]*m[1])/delta
        v=(m[2]**2-m[1]*m[3])/delta
        S2=Q([v,u,1])
        gate=Q([K(0),K(0)]+[hh[j](al)/K(j+2) for j in range(5)])
        rem=gate%S2
        norm=rem[0]**2-u*rem[0]*rem[1]+v*rem[1]**2
        assert norm and S2.gcd(gate)==1
        cop=lambda z:[int(c) for c in z.to_list()]
        cert.append(dict(modulus=ffco, leadIndex=lead_index, leadInv=cop(leading_inv),
                         a=cop(al), bezout=[[cop(c) for c in z.coeffs()] for z in vec],
                         deltaInv=cop(delta.inverse()), normInv=cop(norm.inverse())))
        print(f"cubic mod 13 / degree {ff.degree()}: linear fibre, nonzero reconstruction and causal norm")
    print("cubic exact projection: gcd degree 45 = X^9 times primitive degree 36")
    return dict(phi=coeffs, phiMod=[int(c) for c in fm.coeffs()], fibres=cert)


if __name__ == "__main__":
    pole()
    w = quad()
    w.update(cubic())
    if len(sys.argv)==3 and sys.argv[1]=="--witness":
        with open(sys.argv[2],"w",encoding="utf-8") as out:
            json.dump(w,out,separators=(",",":"))
            out.write("\n")

