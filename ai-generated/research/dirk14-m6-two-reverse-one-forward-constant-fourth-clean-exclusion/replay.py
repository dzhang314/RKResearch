#!/usr/bin/env python3
"""Independently verify clean-fourth padded resultants over split fixed fields."""
from functools import lru_cache
from math import isqrt, prod
from sys import argv

D=(1,-27,225,-825,1485,-1287,429)
def evaluate(poly,t,p):
    v=0
    for c in reversed(poly):
        v=(v*t+c)%p
    return v

def trim(f):
    while f and not f[-1]:
        f.pop()
    return f

def poly_divide(f,g,p):
    f=trim(list(f))
    q=[0]*max(0,len(f)-len(g)+1)
    while len(f)>=len(g):
        k=len(f)-len(g)
        q[k]=s=f[-1]*pow(g[-1],-1,p)%p
        for j,r in enumerate(g):
            f[j+k]=(f[j+k]-s*r)%p
        trim(f)
    return trim(q),f

def gcd(f,g,p):
    f,g=list(f),list(g)
    while g:
        f,g=g,poly_divide(f,g,p)[1]
    return f

def sylvester(f,g,p):
    # Keep both declared degrees, including at a sampled degree drop.
    m,n=len(f)-1,len(g)-1
    mat=[[0]*(m+n) for _ in range(m+n)]
    for i in range(n):
        mat[i][i:i+m+1]=f[::-1]
    for i in range(m):
        mat[n+i][i:i+n+1]=g[::-1]
    v=1
    for j in range(m+n):
        i=next((i for i in range(j,m+n) if mat[i][j]%p),None)
        if i is None:
            return 0
        if i!=j:
            mat[i],mat[j]=mat[j],mat[i]
            v=-v
        pivot=mat[j][j]%p
        v=v*pivot%p
        ip=pow(pivot,-1,p)
        for i in range(j+1,m+n):
            s=mat[i][j]*ip%p
            for k in range(j,m+n):
                mat[i][k]=(mat[i][k]-s*mat[j][k])%p
    return v%p

def interpolate(values,p):
    # Newton interpolation at the complete list 0,1,...,n (all distinct).
    values=list(values)
    result=[0]*len(values)
    basis=[1]
    factorial=1
    for j in range(len(result)):
        c=values[0]*pow(factorial,-1,p)%p
        for k,b in enumerate(basis):
            result[k]=(result[k]+c*b)%p
        values=[(b-a)%p for a,b in zip(values,values[1:])]
        basis=[((basis[k-1] if k else 0)-j*(basis[k] if k<len(basis) else 0))%p
               for k in range(len(basis)+1)]
        factorial=factorial*(j+1)%p
    return trim(result)

def plain(P,a,p):
    def fp(r):
        H=(1+r*r-4*r)%p
        g=-r*(1+r)%p
        W=(3*g**4*H-4*(1+r)*g**3*H**2+6*r*g*g*H**3)%p
        f=[c*((2*r-1)*r**j-r**3*(2-r))%p for j,c in enumerate(P)]
        f2=[c*((2*r-1)*g**j*H**(5-j)-W)%p for j,c in enumerate(P)]
        f3=[(2*a**3*H)%p,(-3*a*a*((1+r)*H+g))%p,
            (5*a*(r*H+(1+r)*g))%p,(-10*r*g)%p]
        return f,f2,f3
    f12=[];f13=[]
    for r in range(86):
        f,f2,f3=fp(r)
        f12.append(sylvester(f,f2,p))
        if r<=33:
            f13.append(sylvester(f,f3,p))
    R=interpolate(f12,p); S=interpolate(f13,p)
    for r in (86,97,112):
        f,f2,f3=fp(r)
        assert evaluate(R,r,p)==sylvester(f,f2,p)
        assert evaluate(S,r,p)==sylvester(f,f3,p)
    return R,S

def flint_resultants(P,a,p):
    from flint import fmpz_mod_mpoly_ctx
    ctx=fmpz_mod_mpoly_ctx.get(("r","u"),modulus=p)
    r,u=ctx.gens()
    H=1+r*r-4*r;g=-r*(1+r)
    F1=(2*r-1)*sum(c*(r*u)**j for j,c in enumerate(P))-r**3*(2-r)*sum(c*u**j for j,c in enumerate(P))
    W=3*g**4*H-4*(1+r)*g**3*H**2+6*r*g*g*H**3
    F2=(2*r-1)*sum(c*(g*u)**j*H**(5-j) for j,c in enumerate(P))-W*sum(c*u**j for j,c in enumerate(P))
    F3=2*a**3*H-3*a*a*((1+r)*H+g)*u+5*a*(r*H+(1+r)*g)*u*u-10*r*g*u**3
    def coefficients(f):
        assert f.degrees()[1]==0
        table=f.to_dict()
        return [int(table.get((i,0),0)) for i in range(f.degrees()[0]+1)]
    R=F1.resultant(F2,"u"); S=F1.resultant(F3,"u")
    divisor=r**6*(r-1)**3
    Q,T=divmod(S,divisor)
    assert T.is_zero() and R.gcd(Q).is_one()
    return coefficients(R),coefficients(S)

# Characteristic-zero factor r^6 in S from the exact minimum Sylvester valuation.
weights1=(0,1,2,3,3,3)
weights3=(0,0,2,2)
rows=[(100,)*i+weights1+(100,)*(2-i) for i in range(3)]
rows+=[(100,)*i+weights3+(100,)*(4-i) for i in range(5)]
@lru_cache(None)
def assignment(i,used):
    if i==8:
        return 0
    return min(rows[i][j]+assignment(i+1,used|(1<<j))
               for j in range(8) if not (used>>j)&1)
assert assignment(0,0)==6

mode=argv[1] if len(argv)>1 else "plain"
assert mode in ("plain","flint","both")
print("exact padded Sylvester r-adic lower valuation: 6")
for p in (1237,1361,202751,202987):
    assert all(p%d for d in range(2,isqrt(p)+1))
    assert 429%p
    roots=[a for a in range(p) if evaluate(D,a,p)==0]
    assert len(roots)==6 and 0 not in roots and 1 not in roots
    rl,sl=[],[]
    divisor=[0]*6+[p-1,3,p-3,1]
    for a in roots:
        P,error=poly_divide(D,[(-a)%p,1],p)
        assert len(P)==6 and P[-1]==429%p and not error
        if mode!="flint":
            R,S=plain(P,a,p)
        if mode!="plain":
            RR,SS=flint_resultants(P,a,p)
            if mode=="both":
                assert RR==R and SS==S
            R,S=RR,SS
        assert len(R)==86 and len(S)==32
        S0,err=poly_divide(S,divisor,p)
        assert not err and len(S0)==23
        assert len(gcd(R,S0,p))==1
        rl.append(R[-1]); sl.append(S0[-1])
    print(f"{p}: all six degrees R=85 S0=22; coprime 6/6; leading products {prod(rl)%p}, {prod(sl)%p}")
