"""Exact read tests (not a joined order-twelve witness)."""
from fractions import Fraction as Q
from importlib.util import module_from_spec,spec_from_file_location
from pathlib import Path
from sympy.polys.rings import ring
import sympy as S
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'dirk14-seven-old-separated-zero-pair-narrow-direct'))
from chart import build,q
from ledger import Exact,Geometry,adj,close_column,defect,plan,restore,sig

def small_branches():
    K=Exact(Q(0),Q(1))
    for n in range(6,10):
        X=[Q(i+1,11)for i in range(n)]
        w=[Q((i+1)*(-1)**i,17)for i in range(n)]
        M=[K.dot(w,[x**j for x in X])for j in range(7)]
        H=[x**7 for x in X]
        g=K.dot(w,H);k=K.dot(w,[x*h for x,h in zip(X,H)])
        sol,r,errs=close_column(K,X,H,M,g,k)
        assert sol==w and not errs and r==max(0,n-7)
        if n==6:
            N=M[:]
            N[6]+=1
            assert close_column(K,X,H,N,g,k)[2]==["D6"]
        if n<=8:
            assert close_column(K,X,H,M,g,k+1)[0] is None
        if n>=8:
            H=[x**6 for x in X]
            g=K.dot(w,H);k=K.dot(w,[x*h for x,h in zip(X,H)])
            p,r,e=close_column(K,X,H,M,g,k)
            assert p is not None and r==1 and not e
            p,r,e=close_column(K,X,H,M,g+1,k)
            assert p is None and r==1 and e
            H=[x**5 for x in X]
            g=K.dot(w,H);k=K.dot(w,[x*h for x,h in zip(X,H)])
            p,r,e=close_column(K,X,H,M,g,k)
            assert p is not None and r==0 and not e
            p,r,e=close_column(K,X,H,M,g,k+1)
            assert p is None and r==0 and e
    print("Exact suffixes 6/7/8/9: power, rank-one/rank-zero, and full Hankel branches audited.",flush=True)

def physical():
    y,z,u1,u2,u3=q(1,3),q(2,3),q(5,9),q(-5,9),q(0)
    e,dat=build(y,z,u1,u2,u3,q(0),q(1),bool)
    _,v,F,H,u,_,_,R,*_=dat
    U=S.Symbol("U")
    d=S.Rational(80635,107913)
    assert S.expand(sum(S.Rational(str(x))*U**i for i,x in enumerate(F))-
                         ((U**2-d)*(U+S.Rational(1,7))))==0
    K2=S.QQ.algebraic_field(S.sqrt(15),S.sqrt(d))
    K=Exact(K2.zero,K2.one)
    Z,O=K.z,K.o
    cv=lambda a:K2.from_sympy(S.Rational(str(a)))
    t=K2.from_sympy(S.sqrt(d))
    ul=[cv(u1),cv(u2),cv(u3),t,-t,-O/7,O/7,O/3,-O/3]
    X=[(O+t)/2 for t in ul]
    G=Geometry(K,X,(O+cv(u))/2,O)
    assert all(K2.to_sympy(s).is_positive and K2.to_sympy(O-s).is_positive for s in [G.x,*X])
    # Test literal scalar guard and its true earlier fourth-contact exit.
    try:plan(G,list(map(cv,R)))
    except ValueError as ex:assert ex.args==(("ordinary third/fourth contact",4),)
    else:raise AssertionError("the unmatched fourth marker unexpectedly passed")
    print("Real narrow scalar fixture exits at its genuine fourth ordinary contact.",flush=True)
    # An independent check of actual conservation with a genuine h placement
    # but WITHOUT imposing D2..D6/k/g high-target polynomials or tree order.
    x=G.x
    y=X[-1]
    hY=-x*x*y*y/(4*(x-y))
    R0=hY*G.w[-1]*G.den[G.U[-1]]
    Hr=G.lift([R0],G.hf)
    r=[h/w for h,w in zip(Hr[3:12],G.w)]
    N=[[Z]*(i+1)for i in range(13)]
    N[-1][-1]=x
    for j,u in enumerate(X):
        f=2*r[j]/(x*x)
        n=min(2,9-j)
        p=K.power_solve(X[-n:],[u-f,u*u/2-x*f])
        for i,mu in enumerate(p,9-n):N[i+3][j+3]=G.w[j]*mu/G.w[i]
        N[-1][j+3]=-G.w[j]*f/G.rho
    N=restore(K,N,G.c)
    Sg=[sig(K,c)for c in G.c]
    sg=[list(a)for a in zip(*Sg)]
    def extend(T):
        M=[r[:3]for r in sg]
        vv=[-K.dot(r[3:],T[3:])for r in sg]
        return K.square(M,vv)+T[3:]
    ds=[defect(K,N,G.wr,G.xr,j)for j in range(7)]
    h=adj(K,N,G.d);g=adj(K,N,h);k=adj(K,N,[x*q for x,q in zip(G.xr,h)])
    assert ds[0]==[Z]*13 and ds[1]==G.d and h==Hr
    assert all(t==extend(t)for t in [*ds,h,g,k])
    # The old donors are the original seven-stage literal decoder,
    # not surrogate features of the raw conservation test.
    P=HERE.parent/'dirk14-seven-old-two-proper-repeats-p4/replay.py'
    spec=spec_from_file_location("literal_old",P)
    o=module_from_spec(spec);spec.loader.exec_module(o)
    o.K,o.Z,o.O=K2,Z,O
    o.R,o.X=ring("c",K2)
    co,_,Ao,D=o.named()
    eq=[D([O if i==j else Z for j in range(7)])for i in range(7)]
    vals=[[o.val(p,x)for x in G.c]for p in eq]
    c=co+G.c
    b=[G.wold[0]]+[Z]*5+[G.wold[1]]+G.wr
    A=Ao+[[o.J(p,x)-o.dot(r,E)for p,E in zip(eq,vals)]+r for x,r in zip(G.c,N)]
    xr=[O-u for u in c]
    assert len(A)==20 and all(len(r)==i+1 for i,r in enumerate(A))
    assert [sum(r,Z)for r in A]==c
    for j,D0 in enumerate(ds):
        full=defect(K,A,b,xr,j)
        assert full==[-K.dot(u,D0)for u in vals]+D0
    print("Actual restored raw prefix conservation for all 7 defects, h/g/k; 20 original row sums and all weighted lifts.",flush=True)
    print("Conservation test has no asserted high targets or rooted order.",flush=True)

if __name__=="__main__":
    small_branches()
    physical()
