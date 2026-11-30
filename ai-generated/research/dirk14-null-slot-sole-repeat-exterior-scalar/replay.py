"""An actual exterior old/late overlap with exact six-contact scalar attachment."""
import runpy
import sys
from pathlib import Path
from types import FunctionType,SimpleNamespace

RESEARCH=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(RESEARCH/"dirk14-null-slot-sole-repeat-scalar"))
from shape import (
    B,D,I,Z,X,J,guard, shape,literal,lift,forced,rat,positive_density,
)
from circuit import mat,moment,nz,var,prod,cofactor_quotient,solve,dp,hull
from lower import orientation,root


def circuit(x):
    w,xi,xs,xb=x
    h=shape(rat(9,20),rat(21,10),w,(1,1,0))
    T,g,bulk=positive_density(h,xi)
    orient,a=orientation(xs,xb)
    return SimpleNamespace(F=[*bulk,T(xs),T(xb),orient],h=h,T=T,g=g,a=a)


def gather(q):
    A=circuit([var(t,i)for i,t in enumerate(q)])
    return A,mat([[t.v]for t in A.F]),mat([t.ds[:4]for t in A.F])


def isolate():
    p=[B(s).mid()for s in ( "3.3246865885052936",".35521740834523624",
                            "1.30762922","1.09477102")]
    for _ in range(10):
        _,f,j=gather(p)
        p=[(t-u).mid()for t,u in zip(p,j.solve(f))]
    _,f,j=gather(p)
    A=mat([[u.mid()for u in row]for row in j.inv().tolist()])
    nz(A.det())
    eps=B("1e-40")
    x=[v+B(0,eps.upper())for v in p]
    y,v,k=gather(x)
    I=mat([[int(i==j)for i in range(4)]for j in range(4)])
    U=I-A*k
    assert all(sum(abs(r).upper()for r in row)<B("1e-8") for row in U.tolist())
    assert all(abs(t)<eps/3 for t in A*f)
    assert all(0 in q for q in v)
    return [D(t)for t in x],y


def old(a,s,fill):
    t=runpy.run_path(str(RESEARCH/"dirk14-null-restore-fourth-delay-eight"/"replay.py"))
    n=t["old_guard"]
    def bracket(q,l,r,p):
        assert (l,r)==("1.54","1.555")
        return t["root"](q,"1.961","1.967",p)
    u=FunctionType(n.__code__,{**n.__globals__,"root":bracket})
    return u(a.v,s.v,[t.v for t in fill])


def prep():
    xx,M=isolate()
    w,xi,xs,xb=xx
    assert I.v<xb.v<xs.v
    s=1-xb;a=M.a;r=xi/xs
    U=xi**4*M.g*r**3/(36*(r-1))
    assert abs(U.v)>B("1e-9")
    assert B("1")<J[6](xs).v and B("1")<J[6](xb).v
    A=literal(M.h);HH=lift(A,r)
    guard(HH.C[3])
    E=hull([xi*t for t in M.h.Y]);Om=X*(X-1)*E*M.T
    fill=[root(M.T,l,r)for l,r in ((".070",".072"),(".243",".246"),(".613",".616"))]
    sites=[Z,I,*[xi*v for v in M.h.Y],xs,xb,*fill]
    for i,t in enumerate(sites):
        for b in sites[:i]:
            assert abs((t-b).v)>B(".032")
    basis=[moment(cofactor_quotient(Om,t,13)) for t in sites]
    weights=[c/prod(t-v for j,v in enumerate(sites)if i!=j)
             for i,(c,t) in enumerate(zip(basis,sites))]
    assert all(abs(v.v)>B("1e-6")for v in weights),[v.v.str(14)for v in weights]
    for t,v,b in zip(sites[2:8],HH.H[2:],basis[2:8]):
        assert 0 in (v*b-t*U).v
    assert 0 in moment(Om).v
    for k in range(14):
        assert 0 in (dp(weights,[t**k for t in sites])-rat(1,k+1)).v
    oldz=old(a,s,fill)
    err=nz(-moment(X*Om).v)
    t,h,*_=forced(M.h.Y,M.h.H)
    print("external old shape sites, a and s:",
          *(t.v.str(14)for t in (xb,xs,a,s)))
    print("strict old guard replay and old z:",oldz.str(14))
    print("strict |U|>1e-9, all 13 live |b|>1e-6 and gap >.032; 72 true low readings")
    print("scalar degree thirteen and strict scalar order-15 error:",err.str(13))
    print("regular forced next position:",(xi*t).v.str(13))
    return SimpleNamespace(H=HH,eta=xs,xb=xb,U=U,Om=Om,fill=fill)


def next_tests(F):
    H=F.H
    Y,G,h=H.Y,H.G,H.H
    xs=F.eta
    B3=hull([I,F.xb,xs])
    xx=[xs*v for v in Y[2:]]+F.fill
    C=hull(xx).der()
    mom=[[p(t)/C(t)for t in xx]for p in [B3.der(),B3+2*X*B3.der(),B3]]
    vals=[[ (dp(H.rows[j],[t**6 for t in Y])-Y[j]**7/7)/h[j],
           dp(H.rows[j],[t*t*g for t,g in zip(Y,h)])/h[j],
           dp(H.rows[j],[t**3*g for t,g in zip(Y,h)])/h[j]] for j in range(2,8)]
    want=[solve([i[6:]for i in mom],[-dp(i[:6],p)for i in mom])for p in zip(*vals)]
    for i,x in enumerate(F.fill):
        v=x/xs
        hd=x*F.U/moment(cofactor_quotient(F.Om,x,13))
        ys,gs,hs=[*Y,v],[*G,Z],[*h,hd]
        at=solve([[t**j for t in ys]for j in range(6)]+[gs,hs,[t*g for t,g in zip(ys,hs)]],
                 H.target(v,Z,hd))
        guard(at[-1])
        R=[dp(at,[t**6 for t in ys])-v**7/7,dp(at,[t*t*z for t,z in zip(ys,hs)]),
            dp(at,[t**3*z for t,z in zip(ys,hs)])]
        diff=[guard(c-hd*g[i])for c,g in zip(R,want)]
        print("unused candidate X and three strict high debts:",x.v.str(11),
              *(r.str(9)for r in diff))


if __name__=="__main__":
    next_tests(prep())
