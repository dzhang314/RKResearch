"""Certified CRT for an exact bivariate resultant in the remaining h,d."""
from math import isqrt
from ctypes import CDLL,c_ulong,c_long,POINTER,c_int
from pathlib import Path
from flint import fmpz,fmpz_poly,fmpz_mpoly_ctx,nmod_mpoly_ctx
from sympy import prevprime
from check_other_star_rank import primitive
from time import monotonic

def encoded(A):
    h,d,u=map(int,A.degrees())
    n=(h+1)*(d+1)
    vals=[0]*(n*(u+1))
    for (i,j,k),c in primitive(A).items():vals[k*n+j*(h+1)+i]=int(c)
    row=[sum(map(abs,vals[k*n:(k+1)*n])) for k in range(u+1)]
    return h,d,u,vals,1+isqrt(sum(x*x for x in row))
def result(A,B,so):
    ha,da,ua,a,ra=encoded(A);hb,db,ub,b,rb=encoded(B)
    wh,wd=ha*ub+hb*ua+1,da*ub+db*ua+1
    if not (wh and wd and ua+ub):raise ValueError("need a nonconstant eliminated variable")
    bound=ra**ub*rb**ua
    ns=wh*wd;C0=CDLL(str(Path(so).resolve()));kernel=C0.rk_mp2
    P=POINTER(c_ulong)
    kernel.argtypes=[P,P,c_long,c_long,c_long,P,c_long,c_long,c_long,c_ulong,c_long,c_long]
    kernel.restype=c_int
    now=monotonic();out=(c_ulong*ns)();M=1;tot=[0]*ns;k=0;p=2**64
    while M<=2*bound:
        p=int(prevprime(p));assert fmpz(p).is_prime() and M%p
        ta=(c_ulong*len(a))(*(x%p for x in a));tb=(c_ulong*len(b))(*(x%p for x in b))
        if not any(ta[ua*(ha+1)*(da+1):]) or not any(tb[ub*(hb+1)*(db+1):]):continue
        assert kernel(out,ta,ha+1,da+1,ua,tb,hb+1,db+1,ub,p,wh,wd)==0
        if not k:
            R=nmod_mpoly_ctx.get(('h','d','U'),p,'lex')
            x0,x1=(R.from_dict({I:x%p for I,x in primitive(Q).items()}) for Q in (A,B))
            direct=x0.resultant(x1,'U').to_dict()
            assert not any(l for i,j,l in direct)
            assert all(out[j*wh+i]==int(q) for (i,j,l),q in direct.items())
            assert len(direct)==sum(v!=0 for v in out)
        inv=pow(M,-1,p)
        tot=[x+M*((y-x)*inv%p) for x,y in zip(tot,out)]
        M*=p;k+=1
    tot=[x if 2*x<=M else x-M for x in tot];assert max(map(abs,tot))<=bound
    C=fmpz_mpoly_ctx.get(('h','d'),ordering='lex')
    P0=C.from_dict({(i,j):tot[j*wh+i] for j in range(wd) for i in range(wh) if tot[j*wh+i]})
    checks=0
    def eval_u(v,H,D,U,h,d):
        q=[]
        n=(H+1)*(D+1)
        for k in range(U+1):
            s=0
            for j in range(D,-1,-1):
                r=0
                for i in range(H,-1,-1):r=v[k*n+j*(H+1)+i]+h*r
                s=r+d*s
            q.append(s)
        return fmpz_poly(q)
    for j in range(1,12):
        h,d=j,-j*j+3
        pa,pb=eval_u(a,ha,da,ua,h,d),eval_u(b,hb,db,ub,h,d)
        if pa.degree()!=ua or pb.degree()!=ub:continue
        v=P0(h,d);assert v==pa.resultant(pb)
        if v:checks+=1
        if checks==3:break
    assert checks==3
    print('exact two-dimensional CRT bound bits/grid/actual/primes/time',
          bound.bit_length(),(wh,wd),P0.degrees(),k,monotonic()-now,flush=True)
    return P0
