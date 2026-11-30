"""A real coupled six-contact scalar/old orientation on the null-slot overlap."""
from shape import (
    B,D,I,Z,X,RESEARCH,J,guard,shape,literal,lift,forced,rat,positive_density,
)
from circuit import Mx,mat,moment,nz,var,prod,cofactor_quotient
from chart import hull,dp
from types import SimpleNamespace, FunctionType
import runpy


def orientation(xs,xb):
    a=(1-xs)/(1-xb)
    la=a**5*(2*a*a-7*a+7)/210
    l=(7*a*a-7*a+2)/210
    return la*J[6](xb)-a*l*J[6](xs),a


def circuit(w,xi,xs,xb):
    S=shape(rat(2,5),rat(15,8),w)
    T,gamma,eq=positive_density(S,xi)
    q,a=orientation(xs,xb)
    F=[*eq,T(xs),T(xb),q]
    return SimpleNamespace(F=F,S=S,T=T,gamma=gamma,a=a)


def read(xx):
    C=circuit(*(var(q,i)for i,q in enumerate(xx)))
    return C,mat([[v.v]for v in C.F]),mat([v.ds[:4]for v in C.F])


def isolate():
    p=[B(q).mid()for q in (".9529085265059808",".8025777653643974",".29933325",".66896722")]
    for i in range(10):
        _,f,J=read(p)
        p=[(z-u).mid()for z,u in zip(p,J.solve(f))]
    _,f,J=read(p)
    U=mat([[x.mid()for x in row]for row in J.inv().tolist()])
    nz(U.det())
    rad=B("1e-45")
    q=[v+B(0,rad.upper())for v in p]
    C,F,J=read(q)
    S=mat([[int(i==j)for i in range(4)]for j in range(4)])-U*J
    assert all(sum(abs(r).upper()for r in row)<B("1e-8")for row in S.tolist())
    assert all(abs(c)<rad/3 for c in U*f)
    assert all(0 in r for r in F)
    return [D(y)for y in q],C


def root(A,l,h):
    l,h=D(B(l)),D(B(h))
    sg=lambda x:1 if x.v>0 else -1 if x.v<0 else 0
    sl=sg(A(l));sr=sg(A(h))
    assert sl*sr==-1,(A,l,h)
    for _ in range(130):
        m=(l+h)/2
        sm=sg(A(m))
        if not sm:
            break
        if sm==sl:l=m
        else:h=m
    t=D(l.v.union(h.v))
    guard(A.der()(t))
    return t


def actual_old(a,s,fill):
    # Same earlier verified actual-guard evaluator, with only its bracket for
    # the old quadratic z changed. Neither its equations nor its rank checks
    # are specialized away, and the frozen source is not modified.
    base=runpy.run_path(str(RESEARCH/"dirk14-null-restore-fourth-delay-eight"/"replay.py"))
    g=base["old_guard"]
    def root_at_new_z(pol,lo,hi,digits):
        assert (lo,hi)==("1.54","1.555")
        return base["root"](pol,"1.520","1.526",digits)
    keep={**g.__globals__,"root":root_at_new_z}
    evaluate=FunctionType(g.__code__,keep)
    return evaluate(a.v,s.v,[t.v for t in fill])


def check():
    xx,C=isolate()
    w,xi,xs,xb=xx
    a=C.a;s=1-xb
    r=xi/xs
    U=xi**4*C.gamma*r**3/(36*(r-1))
    assert abs(U.v)>B("3e-8")
    assert B(".2")<J[6](xs).v and B(".2")<J[6](xb).v
    T=C.T
    fill=[root(T,*iv) for iv in [(".023",".025"),(".130",".132"),(".513",".516")]]
    co=literal(C.S);H=lift(co,r)
    eta=xs
    E=hull([xi*t for t in C.S.Y])
    Om=X*(X-1)*E*T
    Sites=[Z,I,*[xi*t for t in C.S.Y],xs,xb,*fill]
    for i,q in enumerate(Sites):
        for t in Sites[:i]:
            assert abs((q-t).v)>B(".021")
    assert 0 in moment(Om).v
    weights=[]
    for j,t in enumerate(Sites):
        m=moment(cofactor_quotient(Om,t,13))
        weights.append(m/prod(t-u for i,u in enumerate(Sites) if i!=j))
    assert all(abs(b.v)>B("5e-9")for b in weights), [b.v.str(15)for b in weights]
    for i in range(14):
        assert 0 in (dp(weights,[t**i for t in Sites])-rat(1,i+1)).v
    for t,h in zip(Sites[2:8],H.H[2:]):
        assert 0 in (t*U-h*moment(cofactor_quotient(Om,t,13))).v
    # At the null repeat the pool remains live. Its first height is zero;
    # the last one's height would be twice this scalar cofactor value.
    hp=xs*U/moment(cofactor_quotient(Om,xs,13))
    guard(hp)
    F=hull([Z,I,a])**2
    pp=F.der()
    for t in fill:
        guard(pp((I-t)/s))
    oldz=actual_old(a,s,fill)
    defect=nz(-moment(X*Om).v)
    t,c,*_=forced(C.S.Y,C.S.H)
    print("strict four-variable inclusion; 13 live scalar sites, gap > .021 and |U| > 3e-8")
    print("eta=X_*, old scale s and true first singleton r:",
          xs.v.str(13),s.v.str(13),r.v.str(13))
    print("three remaining singleton labels:",
          *(p.v.str(13) for p in fill))
    print("actual old quadratic root, copy/restore/rank checks and 200 rooted profiles:",oldz.str(13))
    print("72 actual low reads before sole repeat; scalar degree thirteen; strict order-15 scalar error:",defect.str(13))
    print("prescribed regular high X and height:",(xi*t).v.str(13),(r**3*c/(36*(r-1))).v.str(13))
    return SimpleNamespace(C=C,xx=xx,a=a,s=s,weights=weights,H=H,fill=fill,U=U,Om=Om,r=r)


if __name__=="__main__":
    check()
