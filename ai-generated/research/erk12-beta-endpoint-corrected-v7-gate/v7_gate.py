"""Necessary first-new receiver gate for every rank-preserving order-twelve extension."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'erk12-beta-endpoint-corrected-mode'))
from exact_early import *
from physical import families,n,choose
from itertools import combinations


def det3P(A):
    p=[[a for a in r]for r in A]
    val=[I(0)]*4
    for i in range(3):
        for j in range(3):
            if i==j:continue
            k=3-i-j;sgn=1 if (j-i)%3==1 else -1
            val=add(val,xy(mul(mul(p[0][i],p[1][j]),p[2][k]),sgn))
    return val

def detT(A):
    A=[list(r)for r in A];q=I(1)
    for j in range(len(A)):
        k=max(range(j,len(A)),key=lambda k:choose(A[k][j]))
        if not A[k][j].sign():return None
        if j!=k:q=-q;A[k],A[j]=A[j],A[k]
        w=A[j][j];q*=w
        for k in range(j+1,len(A)):
            r=A[k][j]/w
            for l in range(j+1,len(A)):A[k][l]-=r*A[j][l]
    return q

def res3(p,q):
    M=[];z=I(0)
    for u in [p,q]:
        for j in range(3):M.append([z]*j+u+[z]*(2-j))
    return detT(M)

def first_new(P):
    A,_,_=physical(P);z,o=I(0),I(1)
    Q6=shape(A,T6);v6=list(Q6.values());lv=[size(t)for t in Q6]
    S7=[t for t in families(7)if n(t)==7];G=shape(A,list(families(7)))
    vs=list(zip(*v6,strict=True))
    Z=nod(P['clk'][:-1]);F=P['F'];h=P['h'];D=deriv(h)
    mu=[];q1=[]
    for a in P['refs']:
        c,u=pdiv(h,[-a,o]);assert all(contains0(r)for r in u)
        q=sum(v/(j+1)for j,v in enumerate(c))/ev(D,a)
        q1.append(q); mu.append(q*(1-a)*ev(Z,a)/ev(F,a))
    a=[sum(w*t**j for w,t in zip(mu,P['refs'],strict=True))for j in range(7)]
    M=[[[a[j+k+1],-a[j+k]]for k in range(3)]for j in range(4)]
    L=[xy(det3P([m for k,m in enumerate(M)if j!=k]),(-1)**(j+3))for j in range(4)]
    out=[]
    for t in S7:
        dec,pp=solve_rect(vs,G[t],12)
        assert all(I.box(a).sign()for a in pp) and all(contains0(dot(r,dec)-a)for r,a in zip(vs,G[t],strict=True))
        m=[Q(1,7*(8+j)*(9+j))-sum(d*Q(1,n*(n+j+1)*(n+j+2))for d,n in zip(dec,lv,strict=True))for j in range(4)]
        f=lin(L,m)
        out.append((t,f,m))
    print('Four necessary payments on 48 true size-seven first12-zero residuals. Cubic constraints assembled.',flush=True)
    for (t,f,_),(u,g,_) in combinations(out,2):
        if not f[-1].sign() or not g[-1].sign():continue
        r=res3(f,g)
        if r is not None and r.sign():
            assert (t,u)==(((),(),(),(),(),()),((),(),(),((),())))
            assert Q(-283,10**67)<r.lo<=r.hi<Q(-282,10**67)
            print('Actual gate obstruction pair:',t,u,'nonzero interval resultant',r.show(),flush=True)
            print('Cubic coefficients:',[a.show()for a in f],[a.show()for a in g],flush=True)
            return t,u,r,f,g
    raise AssertionError('no separated cubic pair')

if __name__=='__main__':
    first_new(early())
