#!/usr/bin/env python3
"""Split-field replay for a single prior a-peer at literal six or seven."""
from flint import fq_default_ctx, fq_default_poly_ctx
from itertools import permutations
from math import prod


def audit(F,R,fixed,a,e,t):
    x=R([0,1])
    P=prod((x-z for z in fixed if z not in (a,e)),start=R([1]))
    sig2,sig3=P[1],-P[0]
    pt,pp=P(t),P(2*t)
    aa=t**3+pt
    s,m=(t*sig2-sig3)/aa,sig3/aa
    D=4-2*s+m
    k=pp/pt
    za=a/t
    other=m/za
    C=x*x-s*x+m
    assert C(za)==0 and C(other)==0 and za+other==s
    B3=(x-1)*(x-2)*(x-other)
    B=x*(x-za)*B3
    H=lambda z:z*z*(2-z)
    Wh=lambda z:z*z*(z-1)*(3*z-7)/3
    W0=lambda z:-z**5/4+5*z**4/4-5*z**3/3
    W1=lambda z:(14-3*z*z-3*z)/12
    pn=H(x)+(aa/pt)*(x-1)*C
    assert pn(2)==k and pn(za)==H(za)
    l0=-(x-1)*(1+(x+2-s)/(3*D))
    others=(x-1)*(x-other)
    L=l0+((-(4+k)/(3*k)-l0(2))/others(2))*others
    V_a=pn(za)
    U_a=Wh(za)-L(za)*V_a
    U=lambda z,v:W0(z)+(W1(z)-L(z))*v
    Um=U(x,pn)
    t2,rem=divmod(Um,B3)
    assert not rem
    inputs=(t,t-a,pt,pp,aa,D,k+4,V_a,U_a,t2[2],P(e),B3(za),W0(za))
    assert all(v!=0 for v in inputs)
    assert t2.degree()==2

    def forms(z,v):
        m1=(z*z-v)/2;m2=(z**3-v)/3;m3=(z**4+(z-2)*v)/4;m4=(z**5+(z*z+z-3-L(z))*v)/5
        m5=-sum(B[j]*mm for j,mm in enumerate((m1,m2,m3,m4),1))
        return (4*(1-z)*v-m5+2*m4+4*m3-8*m2,m4-11*m3/3+3*m2-(1-z)*v/3)

    raw=forms(x,pn)
    raw_a=forms(za,V_a)
    cj=((1+s)/5,F(-1)/5)
    gg,inv,_=pn.xgcd(B3); assert gg==R([1])
    lower=[r*inv%B3 for r in raw]
    def inter(z,h):
        return [r+(hh-r(z))/B3(z)*B3 for r,hh in zip(lower,h)]
    def gates(Z,v0,heads,fresh):
        delta=v0-H(Z);d8=5*(Z-2)*delta/4
        ev=(Z*Z-4)*delta-B(Z)
        ew=W0(Z)+W1(Z)*v0-Wh(Z)+delta/3
        div=B3*(x-Z) if fresh else B3
        outs=[]
        for rr,hh,ee in zip(raw,heads,(ev,ew)):
            eq,rem=divmod(d8*(rr-hh*pn)-Um*ee,div)
            assert not rem
            assert eq.degree() == (2 if fresh else 3)
            outs.append(eq)
        E=e/t
        missed=[d8*rr-W0(E)*ee for rr,ee in zip(forms(E,F(0)),(ev,ew))]
        repeat=F(1)
        if fresh:
            pairs=[]
            for rr,rr_a,hh,ee in zip(forms(za,F(0)),raw_a,heads,(ev,ew)):
                qq=(hh(za)*V_a-rr_a)/U_a
                pairs.append((rr+qq*W0(za),ee+qq*d8))
            repeat=pairs[0][0]*pairs[1][1]-pairs[0][1]*pairs[1][0]
        assert all(v!=0 for v in (d8,*missed,repeat))
        assert outs[0].gcd(outs[1]).degree()==0
        return (d8,*missed,repeat,outs[0].leading_coefficient(),outs[1].leading_coefficient())

    v0=F(0)
    h_at_a=[(r_a-r0/W0(za)*U_a)/V_a for r_a,r0 in zip(raw_a,forms(za,v0))]
    first=gates(za,v0,inter(za,h_at_a),False)
    roots=t2.roots()
    assert len(roots)==2 and all(mult==1 for _,mult in roots)
    second=[]
    for Z,_ in roots:
        v0=pn(Z)
        assert v0!=0 and B3(Z)!=0 and Z!=za
        second.append(gates(Z,v0,inter(Z,[r/v0 for r in forms(Z,v0)]),True))
    return inputs,first,*second


def checks(rows,prime):
    return tuple(prod(int(x.norm()) for x in col)%prime for col in zip(*rows))


expected = {
    653:((1,143,186,92,329,298,644,587,74,542,131,36,207),
         (649,529,445,1,90,134),(264,492,81,335,240,264)),
    787:((204,374,404,139,1,139,435,70,269,326,735,642,433),
         (64,653,469,1,110,286),(716,209,362,239,209,241)),
}
for prime in expected:
    F=fq_default_ctx(prime,12,"u")
    R=fq_default_poly_ctx(F)
    x=R([0,1])
    d5=132*x**5-330*x**4+300*x**3-120*x*x+20*x-1
    fixed=[F(i) for i in range(prime) if d5(F(i))==0]
    assert len(fixed)==d5.degree()==5
    rows=[]
    for a,e in permutations(fixed,2):
        P=prod((x-z for z in fixed if z not in (a,e)),start=R([1]))
        sig2,sig3=P[1],-P[0]
        cc=a*a*(x**3+P)+(x*sig3-x*x*sig2)*a+x*x*sig3
        assert cc.degree()==3 and cc.leading_coefficient()==2*a*a
        roots=cc.roots()
        assert len(roots)==3 and all(mult==1 for _,mult in roots)
        rows.extend(audit(F,R,fixed,a,e,t) for t,_ in roots)
    assert len(rows)==60
    guards=checks([row[0] for row in rows],prime)
    same=checks([row[1] for row in rows],prime)
    fresh=checks([v for row in rows for v in row[2:]],prime)
    assert (guards,same,fresh)==expected[prime]
    print(prime,"60 cubic roots",guards,"60 eighth at a",same,"120 fresh eighth roots",fresh)
