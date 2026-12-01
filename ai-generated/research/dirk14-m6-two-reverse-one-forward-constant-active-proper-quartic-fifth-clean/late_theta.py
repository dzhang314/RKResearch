#!/usr/bin/env python3
"""Theta fourth: exact original resultant guard and independent padded replay."""
from math import isqrt
from flint import fmpz_mpoly_ctx, fmpz_mod_mpoly_ctx, fmpz_mod_poly_ctx

D=[1,-27,225,-825,1485,-1287,429]
def cut(f,a,C):
    out=[C.constant(0)]*(len(f)-1)
    out[-1]=C.constant(1)*f[-1]
    for j in range(len(out)-2,-1,-1):out[j]=f[j+1]+a*out[j+1]
    return out

def polys(q,r,u,a,th):
    H=1+r*r-4*r;g=-r*(1+r);A=r**3*(2-r)
    W=3*g**4-4*(1+r)*g**3*H+6*r*g*g*H*H
    S1=(1+r)*H+g;S2=-6*r*r;S3=r*g
    F=sum(c*u**i*((2*r-1)*r**i-A) for i,c in enumerate(q))
    G=sum(c*u**i*((2*r-1)*g**i*H**(4-i)-W) for i,c in enumerate(q))
    B=(10*a**4-14*th*a**3)*H+(-14*a**3+21*th*a*a)*u*S1+(21*a*a-35*th*a)*u*u*S2+(-35*a+70*th)*u**3*S3
    return F,G,B

def removed(r):
    return r**12*(r-1)**14*(2*r-1)**8*(r-2)**4*(r+1)**2

C=fmpz_mpoly_ctx.get(("a","theta","r","u"));a,th,r,u=C.gens()
q=cut(cut(D,a,C),th,C)
F,G,B=polys(q,r,u,a,th)
R=F.resultant(G,"u");R0,Z=divmod(R,removed(r))
assert Z.is_zero() and R.degrees()[2]==56 and R0.degrees()[2]==16
print("integer exact original Res_u(F1,F2) guard degree 40; residual degree 16")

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

for p in (1237,1361,202751,202987):
    assert all(p%i for i in range(2,isqrt(p)+1)) and (429*2*3*5*7)%p
    C=fmpz_mod_mpoly_ctx.get(("r","u"),modulus=p);r,u=C.gens()
    Ct=fmpz_mod_poly_ctx(p); X=Ct.gen(); dd=Ct(D)
    roots=[a for a in range(p) if int(dd(a))==0]
    assert len(roots)==6 and 0 not in roots and 1 not in roots
    def out(z):
        cs=z.to_dict();n=z.degrees()[0]
        return Ct([int(cs.get((i,0),0)) for i in range(n+1)])
    done=0
    for a in roots:
        for th in roots:
            if a==th:continue
            qq=(dd//(X-a))//(X-th)
            assert qq*(X-a)*(X-th)==dd
            q=[int(c) for c in qq.coeffs()]
            F,G,B=polys(q,r,u,a,th)
            R=out(F.resultant(G,"u"));S=out(F.resultant(B,"u"))
            assert R.degree()==56 and S.degree()<=27
            rf=[];sf=[]
            for j in range(57):
                f,g,b=scalar_f(q,j,a,th,p)
                rf.append(pad(f,g,p))
                if j<=27:sf.append(pad(f,b,p))
            r2=Ct(recover(rf,p));s2=Ct(recover(sf,p))
            assert r2==R and s2==S
            f,g,b=scalar_f(q,73,a,th,p)
            assert int(R(73))==pad(f,g,p) and int(S(73))==pad(f,b,p)
            r0,remainder=divmod(R,removed(X))
            assert remainder.is_zero() and r0.degree()==16
            assert r0.gcd(S).is_one()
            done+=1
    assert done==30
    print(p,"all 30 fourth-theta charts: full original degree and residual 16; padded interpolation match, gcd one")
