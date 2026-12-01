#!/usr/bin/env python3
from math import isqrt
from flint import fmpz_mod_mpoly_ctx, fmpz_mod_poly_ctx

D=[1,-27,225,-825,1485,-1287,429]

def pad(f,g,p):
    n,m=len(f)-1,len(g)-1
    A=[[0]*(n+m) for _ in range(n+m)]
    for i in range(m):A[i][i:i+n+1]=f[::-1]
    for i in range(n):A[m+i][i:i+m+1]=g[::-1]
    ans=1
    for i in range(n+m):
        j=next((j for j in range(i,n+m) if A[j][i]),None)
        if j is None:return 0
        if i!=j:A[j],A[i]=A[i],A[j];ans=-ans
        c=A[i][i];ans=ans*c%p; inv=pow(c,-1,p)
        for j in range(i+1,n+m):
            s=A[j][i]*inv%p
            if s:
                for k in range(i,n+m):A[j][k]=(A[j][k]-s*A[i][k])%p
    return ans%p

def scalar_f(q,r,a,th,p):
    H=(1+r*r-4*r)%p;g=(-r*(1+r))%p;A=r**3*(2-r)%p
    z=(3*g**4-4*(1+r)*g**3*H+6*r*g*g*H*H)%p
    F=[c*((2*r-1)*pow(r,i,p)-A)%p for i,c in enumerate(q)]
    G=[c*((2*r-1)*pow(g,i,p)*pow(H,4-i,p)-z)%p for i,c in enumerate(q)]
    B=[(10*a**4-14*th*a**3)*H,(-14*a**3+21*th*a*a)*((1+r)*H+g),
       (21*a*a-35*th*a)*(-6*r*r),(-35*a+70*th)*r*g]
    return F,G,[b%p for b in B]

def recover(vals,p):
    d=list(vals);n=len(d)
    for k in range(1,n):
        pinv=pow(k,-1,p)
        for i in range(n-1,k-1,-1):d[i]=(d[i]-d[i-1])*pinv%p
    out=[d[-1]]
    for i in range(n-2,-1,-1):
        nxt=[0]+out
        for j,x in enumerate(out):nxt[j]=(nxt[j]-i*x)%p
        nxt[0]=(nxt[0]+d[i])%p
        out=nxt
    return out


def add(f,g,p):
    z=[0]*max(len(f),len(g))
    for i,x in enumerate(f):z[i]=(z[i]+x)%p
    for i,x in enumerate(g):z[i]=(z[i]+x)%p
    return z

def mul(f,g,p):
    z=[0]*(len(f)+len(g)-1)
    for i,x in enumerate(f):
        for j,y in enumerate(g):z[i+j]=(z[i+j]+x*y)%p
    return z

def signed(f,s,p):return [s*x%p for x in f]

def scalar_det(fs,r,p):
    H=(1+r*r-4*r)%p;g=(-r*(1+r))%p
    V=[fs,[[c*pow(r,i,p)%p for i,c in enumerate(f)] for f in fs],
       [[c*pow(g,i,p)*pow(H,4-i,p)%p for i,c in enumerate(f)] for f in fs]]
    out=[0]
    for i,j,k,s in ((0,1,2,1),(0,2,1,-1),(1,0,2,-1),
                    (1,2,0,1),(2,0,1,1),(2,1,0,-1)):
        out=add(out,signed(mul(mul(V[0][i],V[1][j],p),V[2][k],p),s,p),p)
    assert not any(out[10:])
    return out[:10]+[0]*max(0,10-len(out))

for p in (1237,1361,202751,202987):
 assert all(p%d for d in range(2,isqrt(p)+1)) and (429*2*3*5*7)%p
 C=fmpz_mod_mpoly_ctx.get(("r","u"),modulus=p);r,u=C.gens()
 Ct=fmpz_mod_poly_ctx(p); X=Ct.gen(); dd=Ct(D)
 roots=[a for a in range(p) if int(dd(a))==0]
 H=1+r*r-4*r;g=-r*(1+r);A=r**3*(2-r)
 W=3*g**4-4*(1+r)*g**3*H+6*r*g*g*H*H
 assert len(roots)==6 and 0 not in roots and 1 not in roots
 def out(z):
    cs=z.to_dict();n=z.degrees()[0]
    return Ct([int(cs.get((i,0),0)) for i in range(n+1)])
 def prim(pol,a):
    return sum(int(c)*pow(a,i+2,p)*pow(i+2,-1,p) for i,c in enumerate(pol.coeffs()))%p
 done=0;fails=[]
 for a in roots:
    rr=dd//(X-a)
    ta=prim(rr,a)
    for th in roots:
        if a==th:continue
        Q=rr//(X-th)
        U=Ct([0])
        for b in roots:
            if b in (a,th):continue
            du=(prim(rr//(X-b),a)-ta*pow(a-b,-1,p))%p
            ell=Q//(X-b)
            U-=ell*pow(du*int(ell(b))%p,-1,p)
        assert U.degree()<=3
        for b in roots:
            if b not in (a,th):
                du=(prim(rr//(X-b),a)-ta*pow(a-b,-1,p))%p
                assert int(U(b))*du%p==p-1
        q=[int(c) for c in Q.coeffs()]
        fs=[[int(c) for c in z.coeffs()] for z in (Q,U,X*U)]
        F=sum(c*u**i*((2*r-1)*r**i-A) for i,c in enumerate(q))
        G=sum(c*u**i*((2*r-1)*g**i*H**(4-i)-W) for i,c in enumerate(q))
        V=[[sum(c*u**i*t(i) for i,c in enumerate(f)) for f in fs] for t in ((lambda i:1),(lambda i:r**i),(lambda i:g**i*H**(4-i)))]
        T=V[0][0]*(V[1][1]*V[2][2]-V[1][2]*V[2][1])-V[0][1]*(V[1][0]*V[2][2]-V[1][2]*V[2][0])+V[0][2]*(V[1][0]*V[2][1]-V[1][1]*V[2][0])
        ds=T.degrees()
        R,rem=divmod(out(F.resultant(G,"u")),X**12*(X-1)**14*(2*X-1)**8*(X-2)**4*(X+1)**2)
        assert rem.is_zero() and R.degree()==16
        assert not T.is_zero() and ds[0]<=12 and ds[1]<=9
        lc=q[-1]*((2*r-1)*r**4-A)
        S=out(F.resultant(T,"u")*lc**(9-ds[1]))
        assert S.degree()<=93
        written=[]
        for t in range(94):
            first,snd,unused=scalar_f(q,t,a,th,p)
            written.append(pad(first,scalar_det(fs,t,p),p))
        assert S==Ct(recover(written,p))
        f,_,_=scalar_f(q,107,a,th,p)
        assert int(S(107))==pad(f,scalar_det(fs,107,p),p)
        gcd=R.gcd(S)
        if not gcd.is_one():fails.append((a,th,ds,list(gcd.coeffs())))
        else:done+=1
 assert done==30 and not fails
 print(p,"all 30 later-theta charts: four fixed residue pivots invertible; padded (4,9) replay agrees, gcd one",flush=True)
