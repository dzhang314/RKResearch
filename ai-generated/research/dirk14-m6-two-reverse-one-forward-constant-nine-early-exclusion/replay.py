#!/usr/bin/env python3
"""Fixed four-head tail: exact quartic residues and all true reverse scalar contacts."""
from itertools import combinations
from math import isqrt, lcm
from flint import fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx

D=(1,-27,225,-825,1485,-1287,429)
L=(-1,56,-756,4200,-11550,16632,-12012,3432)
assert tuple((i+1)*L[i+1] for i in range(7))==tuple(56*c for c in D)

def ev(f,a,p):
    z=0
    for k in f[::-1]:z=(z*a+k)%p
    return z

def divide(f,a,p):
    c=[0]*(len(f)-1);c[-1]=f[-1]%p
    for j in range(len(c)-2,-1,-1):
        c[j]=(f[j+1]+a*c[j+1])%p
    assert (a*c[0]+f[0])%p==0
    return c

def Jx(f,t,p):
    return sum(c*pow(t,j+2,p)*pow(j+2,-1,p) for j,c in enumerate(f))%p

def third(x,y,z):
    return z*(x*x+y*y-4*x*y)+x*y*(x+y)

def pad_nonzero(E,Q,F):
    # Exact 8x8 padded resultant, degree pair (6,2).
    ee=[E[i] for i in range(7)][::-1]
    qq=[Q[i] for i in range(3)][::-1]
    M=[[F(0) for _ in range(8)] for _ in range(8)]
    for i in range(2):M[i][i:i+7]=ee
    for i in range(6):M[i+2][i:i+3]=qq
    for i in range(8):
        j=next((j for j in range(i,8) if not M[j][i].is_zero()),None)
        if j is None:return False
        if j!=i:M[i],M[j]=M[j],M[i]
        inv=F(1)/M[i][i]
        for j in range(i+1,8):
            a=M[j][i]*inv
            if not a.is_zero():
                for k in range(i,8):M[j][k]-=a*M[i][k]
    return True

for p in (1237,1361,202751,202987):
    assert all(p%d for d in range(2,isqrt(p)+1)) and (429*2*3*5*7)%p
    C=fmpz_mod_poly_ctx(p);X=C.gen()
    roots=[a for a in range(p) if ev(D,a,p)==0]
    assert len(roots)==6 and 0 not in roots and 1 not in roots
    H=(X*X-X)*C(list(D))
    beta={}
    for b in roots:
        Q,re=divmod(H,X-b)
        assert re.is_zero() and Q(b)!=0
        beta[b]=sum(int(Q[i])*pow(i+1,-1,p) for i in range(8))*pow(int(Q(b)),-1,p)%p
        assert beta[b] and beta[b]*56*pow(ev(L,b,p),2,p)%p==1

    for a in roots:
        P0=divide(D,a,p);fixed=[b for b in roots if b!=a]
        W=C([0]);norm=[]
        for b in fixed:
            rate=beta[b]*ev(divide(P0,b,p),b,p)*Jx(P0,b,p)%p
            assert rate
            B=C([1]);der=1
            for d in fixed:
                if d!=b:B*=X-d;der=der*(b-d)%p
            W+=pow(rate*der%p,-1,p)*B
            norm.append(rate)
        assert W.degree()==4 and all(W(b)!=0 for b in (0,a,1))
        unit,fac=W.factor()
        prodW=C([int(unit)])
        for Q,m in fac:
            assert m==1 and Q.is_irreducible()
            prodW*=Q
        assert prodW==W and sum(Q.degree() for Q,m in fac)==4
        deg=lcm(*(Q.degree() for Q,m in fac))
        F=fq_default_ctx(p,deg);CC=fq_default_poly_ctx(F);X2=CC.gen()
        W2=CC([int(W[i]) for i in range(5)])
        unit,fac2=W2.factor()
        chk=CC([unit]);tail=[]
        for Q,m in fac2:
            assert Q.degree()==1 and m==1
            chk*=Q
            tail.append(-Q[0]/Q[1])
        assert chk==W2 and len(tail)==4
        Y=[1-z for z in tail]
        assert all(not b.is_zero() for b in Y)
        assert all(not (b-c).is_zero() for b,c in combinations(Y,2))
        I=[third(b,c,d) for b,c in combinations(Y,2) for d in Y if d not in (b,c)]
        II=[e for w in (F(1),F(1-a)) for b,c in combinations(Y,2)
            for e in (third(b,c,w),third(w,b,c),third(w,c,b))]
        assert len(I)==12 and len(II)==36 and all(not j.is_zero() for j in I+II)
        P=sum(c*(1-X2)**j for j,c in enumerate(P0))
        pair=[]
        for b,c in combinations(Y,2):
            pair.append(P(c)*b**3*(2*c-b)-P(b)*c**3*(2*b-c))
        assert len(pair)==6 and all(not v.is_zero() for v in pair)
        pairs=0
        for b in Y:
            for z in Y:
                if b==z:continue
                E=P(b)*X2**3*(2*b-X2)-P*b**3*(2*X2-b)
                Q=(z+b)*X2*X2+(b*b-4*b*z)*X2+z*b*b
                assert E.degree()==6 and Q.degree()<=2 and not Q.is_zero()
                assert E.gcd(Q).degree()==0 and pad_nonzero(E,Q,F)
                pairs+=1
        assert pairs==12
        print(f"{p}, a={a}: degree-4 tail, split degree {deg}; 12 + 36 cubics, 6 P-ratios, 12 padded Q/E pairs nonzero")
