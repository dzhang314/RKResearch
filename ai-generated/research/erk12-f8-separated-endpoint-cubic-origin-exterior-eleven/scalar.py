"""Exact scalar exterior fibre and two original normalized fifth observations."""
import os,runpy,contextlib,io
from hashlib import sha256
from pathlib import Path
from fractions import Fraction
from flint import arb,ctx,fmpq
from kernel import *
ctx.prec=1700
z,o=arb(0),arb(1)
def Q(a=0,b=1):
    a=Fraction(a)/b
    return arb(fmpq(a.numerator,a.denominator))
def guard(v):assert 0 not in v,v
def eq(v):assert 0 in v and abs(v)<Q('1e-100'),v
def data(verbose=True):
    P=Path(os.environ.get('RK_RESEARCH_DIR',Path(__file__).resolve().parent.parent))
    local=Path(__file__).resolve().parent.parent/'erk12-f8-separated-endpoint-cubic-origin-exterior-fifth-projection'
    p=Path(os.environ.get('RK_PROJECTION_DIR',str(P/local.name if (P/local.name).exists()else local)))/'verify.py'
    assert sha256(p.read_bytes()).hexdigest()=='6796bc08108ce0cf823943b048504296455de3019c41ccb94c3de8c83db3e363'
    with contextlib.redirect_stdout(io.StringIO()):w=runpy.run_path(str(p))
    ctx.prec=1700
    from sympy import Poly
    T,v=w['T'],w['v']
    def c(b):return Q(Fraction(int(b.p),int(b.q)))
    J=[c(Poly(w['J'],T).nth(i))for i in range(6)]
    W=[c(Poly(w['Q4'],T).nth(i))for i in range(6)]
    V=(Q(5893700)-Q(5893700**2+4*3603619*146055).sqrt())/Q(2*3603619)
    eps=-ev(J,V,z)/ev(W,V,z)
    assert Q('-0.025')<V<Q('-.024') and eps>Q('1e-7')
    O=[b+eps*d for b,d in zip(J,W)]
    rr=[]
    for l,h in ((202,205),(459,461),(713,718),(908,912)):
        l,h=fmpq(l,1000),fmpq(h,1000)
        ll,hh=ev(O,arb(l),z),ev(O,arb(h),z)
        assert ll*hh<0
        for _ in range(666):
            m=(l+h)/2;v0=ev(O,arb(m),z);guard(v0)
            if v0*ll>0:l,ll=m,v0
            else:h,hh=m,v0
        rr.append(arb(arb((l+h)/2),arb((h-l)/2)))
    a=rr[1]
    ss=list(map(c,w['X'])); s,t,W0,x=ss
    # First two late actual receivers are the exterior root and largest remaining interior.
    T=[s,t,z,W0,x,V,rr[3],rr[0],rr[2],a,o]
    gg=[integ(nodal(T[:i]+T[i+1:],Q),Q)for i in range(len(T))]
    for g in gg:guard(g)
    gamma=[g/eps for g in gg[:-1]]
    eq(gamma[0]-o)
    for i,g in zip((0,1,3,4),w['g']):eq(gamma[i]-c(g))
    b=[g/ev(nodal(T[:i]+T[i+1:],Q),t,z)for i,(g,t)in enumerate(zip(gg,T))]
    for k in range(12):eq(dot(b,[v**k for v in T],z)-o/(k+1))
    assert all(abs(u-v)>Q('.024')for u,v in combinations(T,2))
    U=[c(Poly(w['U'],v).nth(i))for i in range(6)]
    W=[c(Poly(w['V'],v).nth(i))for i in range(5)]
    A=linterp(T[:4],[g*ev(U,y,z)for g,y in zip(gamma,T[:4])],Q,guard)
    B=linterp(T[:4],[g*ev(W,y,z)for g,y in zip(gamma,T[:4])],Q,guard)
    p=gamma[4]*ev(W,x,z)-ev(B,x,z)
    q=gamma[4]*ev(U,x,z)-ev(A,x,z)
    guard(p);guard(q)
    C=(gamma[5]*ev(U,V,z)-ev(A,V,z))/q
    eq(gamma[5]*ev(W,V,z)-ev(B,V,z)-p*C)
    # Actual nonzero scalar donor pivot for the seventh-column final fifth equality.
    ids=(0,1,3,4,5)
    coeffs=solve([[T[i]**j for j in range(1,5)]+[T[i]/gamma[i]]for i in ids],
                 [T[i]**2/gamma[i]for i in ids],Q,guard)
    P=[z,z]+[v/(j+2)for j,v in enumerate(coeffs[:4])]
    AP=linterp(T[:4],[g*ev(P,y,z)for g,y in zip(gamma,T[:4])],Q,guard)
    L=gamma[4]*ev(P,x,z)-ev(AP,x,z);guard(L)
    eq(L-(p-coeffs[3]*q))
    D=(gamma[6]*ev(P,T[6],z)-ev(AP,T[6],z))/L
    early=nodal(T[:4],Q); late=T[4:10]
    ns=[nodal(late[:i]+late[i+1:],Q)for i in range(6)]
    q0=ns[0]
    PP=[]
    for u,c,k in ((V,C,1),(T[6],D,2)):
        PP.append([ev(early,u,z)*a-c*ev(early,x,z)*b for a,b in zip(ns[k],q0)])
    if verbose:print('Exact exterior scalar root retained; actual first shared fifth cross paid; both later projective target values reconstructed on true columns')
    return dict(a=a,T=T,b=b,gamma=gamma,obs=PP,den=q0,den_scale=ev(early,x,z))
if __name__=='__main__':data()
