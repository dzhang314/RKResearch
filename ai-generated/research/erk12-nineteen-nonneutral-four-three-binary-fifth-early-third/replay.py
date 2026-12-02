#!/usr/bin/env python3
"""Exact split-field replay for the binary t=a third-row branch.

The finite calculations use python-flint. No clock is numerically sampled.
"""
from itertools import permutations
from math import prod

from flint import fq_default_ctx, fq_default_poly_ctx


def audit(F, poly, fixed, a, e):
    x = poly([0,1])
    t = a
    P = prod((x-z for z in fixed if z not in (a,e)),start=poly([1]))
    sig2,sig3 = P[1],-P[0]
    pt,pp = P(t),P(2*t)
    aa = t**3+pt
    s,m = (t*sig2-sig3)/aa,sig3/aa
    D = 4-2*s+m
    k = pp/pt
    C = x*x-s*x+m
    B3 = (x-2)*C
    B = x*(x-1)*B3
    H = lambda z:z*z*(2-z)
    Wh = lambda z:z*z*(z-1)*(3*z-7)/3
    W0 = lambda z:-z**5/4+5*z**4/4-5*z**3/3
    W1 = lambda z:(14-3*z*z-3*z)/12
    pn = H(x)+(aa/pt)*(x-1)*C
    assert pn(2) == k and pn(1) == 1
    l0 = -(x-1)*(1+(x+2-s)/(3*D))
    L = l0+((-(4+k)/(3*k)-l0(2))/D)*C
    U = lambda z,v:W0(z)+(W1(z)-L(z))*v
    Um = U(x,pn)
    t2,rem = divmod(Um,B3)
    assert not rem and t2.degree()==2
    inputs = (t,pt,pp,aa,D,k+4,L(1),t2[2],P(e),B3(1))
    assert all(v!=0 for v in inputs)

    def forms(z,v):
        m1=(z*z-v)/2
        m2=(z**3-v)/3
        m3=(z**4+(z-2)*v)/4
        m4=(z**5+(z*z+z-3-L(z))*v)/5
        m5=-sum(B[j]*mm for j,mm in enumerate((m1,m2,m3,m4),1))
        return (4*(1-z)*v-m5+2*m4+4*m3-8*m2,
                m4-11*m3/3+3*m2-(1-z)*v/3)

    raw = forms(x,pn)
    cj = ((1+s)/5,F(-1)/5)
    gg, inv, _ = pn.xgcd(B3)
    assert gg==poly([1])
    lower = [r*inv%B3 for r in raw]

    def interpolants(z,h):
        return [r+(hh-r(z))/B3(z)*B3 for r,hh in zip(lower,h)]

    def gates(Z,v0,heads,fresh):
        delta = v0-H(Z)
        Da = 5*(Z-2)*delta/4
        ev = (Z*Z-4)*delta-B(Z)
        ew = W0(Z)+W1(Z)*v0-Wh(Z)+delta/3
        assert Da!=0
        divisor = B3*(x-Z) if fresh else B3
        outs = []
        for rr,hh,ee in zip(raw,heads,(ev,ew)):
            eq,rem = divmod(Da*(rr-hh*pn)-Um*ee,divisor)
            assert not rem and eq.degree() == (2 if fresh else 3)
            outs.append(eq)
        assert outs[0].gcd(outs[1]).degree()==0
        E=e/t
        missed = [Da*rr-W0(E)*ee for rr,ee in zip(forms(E,F(0)),(ev,ew))]
        assert all(v!=0 for v in missed)
        repeat=F(1)
        if fresh:
            pairs=[]
            for rr,hh,cc,ee in zip(forms(F(1),F(0)),heads,cj,(ev,ew)):
                qq=cc-hh(1)/L(1)
                pairs.append((rr+qq*W0(F(1)),ee+qq*Da))
            repeat=pairs[0][0]*pairs[1][1]-pairs[0][1]*pairs[1][0]
            assert repeat!=0
        return (Da,*missed,repeat,outs[0].leading_coefficient(),outs[1].leading_coefficient())

    # Physical 8 at a=t: opposite amplitude, V8=0.
    Z0,v0 = F(1),F(0)
    h_at_1 = [(rr/W0(Z0)+cc)*L(1) for rr,cc in zip(forms(Z0,v0),cj)]
    first = gates(Z0,v0,interpolants(Z0,h_at_1),False)

    # Four actual model reads calibrate the two cubic head polynomials.
    # The degree-two T2 splits over GF(p^2), including if irreducible over GF(p).
    roots=t2.roots()
    assert len(roots)==2 and all(multiplicity==1 for _,multiplicity in roots)
    second=[]
    for Z,_ in roots:
        v0=pn(Z)
        assert v0!=0 and B3(Z)!=0 and Z!=1
        hs=interpolants(Z,[r/v0 for r in forms(Z,v0)])
        second.append(gates(Z,v0,hs,True))
    return inputs,first,*second


def checksum(rows,prime):
    return tuple(prod(int(x.norm()) for x in col)%prime for col in zip(*rows))


expected = {
    479:((21,356,244,267,35,23,109,115,356,18),
         (168,375,194,1,35,137),(137,323,221,393,270,355)),
    653:((96,477,257,438,178,230,562,275,477,124),
         (49,340,440,1,176,313),(275,310,335,204,157,526)),
}
for prime in expected:
    F=fq_default_ctx(prime,2,"u")
    poly=fq_default_poly_ctx(F)
    x=poly([0,1])
    d5=132*x**5-330*x**4+300*x**3-120*x*x+20*x-1
    fixed=[F(i) for i in range(prime) if d5(F(i))==0]
    assert len(fixed)==d5.degree()==5
    rows=[audit(F,poly,fixed,a,e) for a,e in permutations(fixed,2)]
    assert len(rows)==20
    guards=checksum([r[0] for r in rows],prime)
    same_a=checksum([r[1] for r in rows],prime)
    new_eight=checksum([v for r in rows for v in r[2:]],prime)
    assert (guards,same_a,new_eight)==expected[prime]
    print(prime,"20 fixed guards",guards, "20 eighth at a",same_a,
          "40 new eighth roots",new_eight)
