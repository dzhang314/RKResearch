"""Actual five-row seed and necessary first scalar tests in the Lobatto field."""
from pathlib import Path
import sys
ROOT=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(ROOT/'erk12-twenty-two-real-lobatto'))
from build22 import (
    K,H,J,Z,O,dt,zer,e,pad,plus,scale,minus,ev,intp,transpose,elim,solve,
    span,in_span,nodal,phi,trees,fac,point
)
mesh=[Z,(O-J/33)/2,(O-H/33)/2,K(1,2),(O+H/33)/2,(O+J/33)/2,O]
mid=K(1,2)
def cardinal(xs,l=O):
    w=[]
    for i,x in enumerate(xs):
        f=nodal(y for j,y in enumerate(xs)if j!=i)
        w.append(ev(intp(f),l)/ev(f,x))
    return w
def act(A,v):
    return [dt(r,v)for r in A]
def cp(c,d):
    return [x*y for x,y in zip(c,d,strict=True)]
def powv(c,n):
    return [x**n for x in c]
def fit(c,v,n):
    return [p[0]for p in solve([point(x,n)for x in c],[[a]for a in v])]
def ker_rank(A,n):
    return len(elim(A,n)[1])
def try_solve(A,B):
    n=len(A)
    W,I=elim([r+[t]for r,t in zip(A,B,strict=True)],n)
    if len(I)!=n:return None
    ans=[r[-1]for r in W]
    assert all(dt(r,ans)==t for r,t in zip(A,B,strict=True))
    return ans
def wrap(a,b):
    cs=[Z,a,b,O,O]
    w=cardinal(cs[:4])
    if not w[3]:return None
    x=b*(b-a)/(2*a*(1-2*a))
    z=1/(24*w[3]*x*a)
    y=(O/(6*w[3])-w[2]*x*a/w[3]-z*b)/a
    R=[[],[a],[b-x,x],[1-y-z,y,z],w]
    assert act(R,[O]*5)==cs
    der=phi(R)
    # The literal fifth row is truthful on all RK words through length four.
    for n in range(1,5):
      for t in trees(n):assert dt(w,der(t))==O/K(fac(t))
    d=minus(act(R,cs),scale(powv(cs,2),K(1,2)))
    if not all(d[i]for i in (1,2,3)):return None
    assert not d[0] and not d[4]
    df=cp(cs,d); f=act(R,d)
    e3=minus(act(R,powv(cs,2)),scale(powv(cs,3),K(1,3)))
    g=act(R,df)
    h=minus(act(R,powv(cs,3)),scale(powv(cs,4),K(1,4)))
    ds=[e3,f,g,h]
    arr=[]
    for j,v in enumerate(ds):
        mm=2 if j<2 else 3
        cc=fit(cs[1:1+mm],[v[i]/d[i]for i in range(1,1+mm)],mm)
        assert all(vv==di*ev(cc,ci)for vv,di,ci in zip(v,d,cs))
        arr.append(cc)
    xC=powv(cs,2)
    F5=act(R,cp(xC,d))
    G5=minus(act(R,powv(cs,4)),scale(powv(cs,5),K(1,5)))
    S=transpose([d,df,cp(xC,d),F5])
    rg=try_solve(S[1:5],G5[1:5])
    assert rg is not None and all(dt(v,rg)==t for v,t in zip(S,G5,strict=True))
    return R,cs,d,arr,rg
def first(cs,d,l):
    M=[powv(cs,k)+[l**(k+1)/(k+1)]for k in range(5)]
    for k in range(3):M.append(cp(powv(cs,k),d)+[Z])
    X,I=elim(M,8)
    return 7 not in I,len(I)
