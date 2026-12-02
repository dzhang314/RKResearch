#!/usr/bin/env python3
"""Common regular ninth root, original projected and literal row checks."""
from hashlib import sha256
from importlib.util import module_from_spec,spec_from_file_location
from pathlib import Path
from types import ModuleType,SimpleNamespace
from sympy import Rational as Q
from flint import arb_poly as AP
import sys

R=Path(__file__).resolve().parents[1]
def pin(name,h):
    p=R/name
    m=p/"SHA256SUMS"
    assert sha256(m.read_bytes()).hexdigest()==h
    for l in m.read_text().splitlines():
        f,z=l.split(maxsplit=1)
        assert sha256((p/z).read_bytes()).hexdigest()==f
    return p
def load(p,n):
    s=spec_from_file_location(n,p/"replay.py")
    m=module_from_spec(s);s.loader.exec_module(m)
    return m

pj=pin("dirk14-null-restore-inverse-jacobi",
       "ad09c66e2686ebdff4bc29839637db56f4f2ccf81088a826f40d5079605021ae")
pc=pin("dirk14-null-restore-fifth-delay-confluent-moments",
       "904ff631c24160d299ef05184536dd757528ab90cc8c6666dc91a31b4b414e4e")
sys.path[:0]=[str(pj),str(pc)]
from inverse import G,scalar_sums,invert,regular_ninth
source=load(pc,"exact_confluent_rows")
C=source.branch(-1,True)
original=source.branch(-1,False)
C.ctx.dps=315
B,D,Mx,ctx=C.B,C.D,C.Mx,C.ctx
Z,I=B(0),B(1)
X=AP([Z,I]);hull=AP.from_roots
J=lambda p:p.integral()
dot=lambda x,y:sum((a*b for a,b in zip(x,y)),Z)
d=lambda q:D(B(str(q)))
J6=C.P([d(q)for q in G(6)])
def nz(x):
    assert 0 not in x,x
    return x

center=(
"0.57047793994200748371472480782679421327274782826679986374824183564531170254445053774743839922771216854441643704",
"0.39416793617663976167909459763083857079095995169320062903368693242122465924648423887730915768881465448994506244",
"0.84970846338767229224419893737773759625904370821859768248205640772338392654869198629110170902570528142627148578",
"1.3059562618831234167071381902458734111414291001035853636416775258828229105219650913044373291038756356790453389",
"0.062494210228264682954330120989494380064900077064834004443253497316881157380917253263673648976532387317106810491",
"0.38200306759499708597184401518067541511582317050269055490153582692657381459597944066990219228012109614501941995",
)
def ev(q):
    r,k,v,eta,b,x=[C.var(t,j)for j,t in enumerate(q)]
    H=C.ingress(r,r*k,v,-1,1)
    t,h,p7=regular_ninth(C,H)
    y=[*H.nodes,t];hs=[*H.height,h]
    top,det=source.cleared_top(y,p7.quo(C.X,True).c,7)
    C.guard(det)
    assert 0 in (det*C.prod(y)-C.prod(hs)).v
    S=scalar_sums(top,eta,d)
    beta,L=invert(S,4,d)
    K=C.P(L)
    U=beta*eta**5*det
    C.guard(U)
    s=1-b
    a=(1-x)/s
    foot=a**4*(2*a*a-7*a+7)/(7*a*a-7*a+2)
    C.guard(J6(a*s));C.guard(J6(s));C.guard(foot)
    ori=J6(a*s)-foot*J6(s)
    F=[*S[5:],K(b),K(x),ori]
    return SimpleNamespace(H=H,r=r,k=k,v=v,t=t,h=h,b=b,x=x,a=a,s=s,U=U,K=K,y=y,hs=hs,eta=eta,foot=foot),\
           Mx([[z.v]for z in F]),Mx([z.ds for z in F])

def isolated():
    c=[B(t).mid()for t in center]
    R=B("1e-88").upper()
    _,F,M=ev(c)
    V=Mx([[q.mid()for q in l]for l in M.inv().tolist()])
    nz(V.det())
    box=[u+B(0,R)for u in c]
    H,Fbox,J=ev(box)
    I6=Mx([[int(i==j)for i in range(6)]for j in range(6)])
    assert all(sum((abs(x).upper()for x in l),Z)<B("1e-4")for l in (I6-V*J).tolist())
    assert all(abs(x)<R/3 for x in V*F)
    assert all(0 in x for x in Fbox)
    assert 0<H.b.v<H.x.v<1 and B(".6591")<H.a.v<B(".6593")
    assert B(".9374")<H.s.v<B(".9376") and B("1.3059")<H.eta.v<B("1.3060")
    print("Six-equation outward common real root, with two assigned old K4 roots and both live old Jacobi feet.")
    return H

def root(p,lh):
    l,h=map(Q,lh)
    sg=lambda x:1 if x>0 else -1 if x<0 else 0
    u=sg(p(B(str(l))))
    assert u*sg(p(B(str(h))))==-1
    for _ in range(80):
        q=(l+h)/2
        w=sg(p(B(str(q))))
        assert w
        if w==u:l=q
        else:h=q
    z=B(str(l)).union(B(str(h)))
    nz(p.derivative()(z))
    return z

def solve(u,v):
    m=Mx(u);nz(m.det())
    return list(m.solve(Mx([[a]for a in v])))
def fit(x,v):
    return AP(solve([[y**j for j in range(len(x))]for y in x],v))

def proof():
    C.ctx.dps=315
    T=isolated()
    K=AP([a.v for a in T.K.c])
    assert K.degree()==4 and K[4]==I
    xb,xs=T.b.v,T.x.v
    assert all(0 in K(z) and 0 not in K.derivative()(z)for z in (xb,xs))
    spare=[root(K,i)for i in ((".149",".151"),(".293",".294"))]
    eta=T.eta.v;xp=[(T.eta*t).v for t in T.y]
    sites=[Z,I,xb,xs,*xp,*spare]
    assert len(sites)==13
    assert all(abs(a-b)>B(".0002")for j,a in enumerate(sites)for b in sites[:j])
    v=[J(hull(sites[:i]+sites[i+1:]))(I)for i in range(13)]
    weights=[nz(x)/nz(hull(sites[:i]+sites[i+1:])(y))for i,(x,y)in enumerate(zip(v,sites))]
    assert all(abs(x)>B("1e-8")for x in v)
    assert all(abs(x)>B("1e-6")for x in [*weights,weights[4]/2])
    V=T.U.v
    assert B("-1.01e-8")<V<B("-9.8e-9")
    assert all(0 in x*V/z-y.v for x,y,z in zip(xp,T.hs,v[4:11]))
    Omega=hull(sites)
    assert 0 in J(Omega)(I)
    assert all(0 in dot(weights,[p**j for p in sites])-I/(j+1)for j in range(14))
    defect=-15*J(Omega*X)(I)
    nz(defect)
    B2=hull([I,xb]);phi=B2*(X-xs)
    live=[*range(4,13),3]
    assert all(0 in sum((weights[i]*sites[i]*V/v[i]*B2(sites[i])*sites[i]**j for i in live),Z)
               for j in range(9))
    print("Exact scalar degree 13, constant cofactor, separated old/early/late roles and all individual weights live; scalar order-15 sign:",1 if defect>0 else -1)
    H=original.ingress(T.r,T.r*T.k,T.v,-1,1)
    assert all(0 in (t-v).v and abs(t.v)>B("1e-4")for t,v in zip(H.height,T.H.height))
    Y,G,hs=[list(a.v for a in u)for u in (H.Y,H.G,H.H)]
    rows=[[q.v for q in b]for b in H.A]
    assert [len(a)for a in rows]==list(range(1,9))
    assert 0 in rows[6][-1] and 0 not in rows[7][-1]
    x9=T.t.v*eta; y9=T.t.v; h9=T.h.v
    assert 0 in x9-xp[-1]
    L3=hull([x9,*spare])
    rho=(T.a*T.foot).v
    assert 0<rho<1
    def lam(p):
        r=J(phi*p)
        return (1-rho)*(r(xs)-r(I))-rho*(r(xb)-r(xs))
    receiver=nz(lam(L3))
    # Exact projected scalar-input relation and its remaining live coefficient.
    A=[[J(phi*X**(j+k))(I)for j in range(1,6)]for k in range(5)]
    p=AP([Z,*solve(A,[-J(phi*X**(6+k))(I)for k in range(5)]),I])
    assert all(0 in J(phi*p*X**j)(I)for j in range(5))
    for f in ((phi**2).derivative(),(X*phi**2).derivative(),phi**2):
        assert 0 in J(J(p)*f)(I)
    last=nz(J(B2*p)(I))
    q=fit([x.v for x in H.nodes],[p(x.v*eta)/nz(h.v)for x,h in zip(H.nodes,H.height)])
    assert 0 in q[4] and 0 in q[5]
    n=T.H.p6[6]
    M=C.X*C.hull(T.H.nodes)
    m=(T.H.p6[5]-n*M[6])/n
    F=(n*M-(C.X-m)*T.H.p6).cut(5)
    L=(T.H.R-m*T.H.Q+3*T.H.h*(1-m)+T.H.la*F[3]+T.H.P*F[4]+T.H.C*F[5]).cut(3)
    q_guard=nz(q[2]-(L[2].v+1)/nz(L[3].v)*q[3])
    assert B("3.8e-5")<receiver<B("4.0e-5")
    assert B("-3.9e-5")<last<B("-3.8e-5")
    assert B("-.063")<q_guard<B("-.061")
    q0=AP([q[j]for j in range(4)])
    theta=6*p(eta)
    assert all(0 in p(y*eta)-theta*g-q0(y)*h for y,g,h in zip(Y,G,hs))
    for x,i in zip([x9,*spare],[10,11,12]):
        assert 0 in p(x)-q0(x/eta)*(x*V/v[i])
    print("Live original receiver, unprojected final slot and remaining projected input coefficient.")
    aa6=[y**6 for y in Y]
    h2=[y*y*h for y,h in zip(Y,hs)];h3=[y**3*h for y,h in zip(Y,hs)]
    physical=[7,2,3,4,5,6]
    S=[[(dot(rows[j],aa6)-Y[j]**7/7-B("15/7")*G[j])/nz(hs[j]),
        dot(rows[j],h2)/hs[j],dot(rows[j],h3)/hs[j]]for j in physical]
    fts=[fit(xp[:6],list(v))for v in zip(*S)]
    for j in (0,1):
        assert hs[j]==Z
        assert 0 in dot(rows[j],aa6)-Y[j]**7/7-B("15/7")*G[j]
        assert 0 in dot(rows[j],h2) and 0 in dot(rows[j],h3)
    W=lam(hull(spare))/receiver
    pred=[q(x9)+q[5]*hull(xp[:6])(x9)*W for q in fts]
    # At the regular forced clock the nine low functions have
    # rank eight. The true Y^6 target is needed as a pivot.
    low=[[y**j for y in Y]+[y9**j]for j in range(6)]+[G+[Z],hs+[h9],
         [y*h for y,h in zip(Y,hs)]+[y9*h9]]
    targets=[q.v for q in H.td(D(y9),C.Z,D(h9))]
    pivot=Mx([[t for t in a[:8]]for a in [*low[:6],*low[6:8]]])
    nz(pivot.det())
    kap=3*H.h.v
    assert all(0 in (F(D(y))+(D(y)-m)*D(h+kap*g)).v
               for y,g,h in zip(Y+[y9],G+[Z],hs+[h9]))
    fl=[*low[:6],aa6+[y9**6],*low[6:8]]
    th=[*targets[:6],y9**7/7+h9*pred[0],*targets[6:8]]
    A9=solve(fl,th)
    assert all(0 in dot(A9,p)-q for p,q in zip(low,targets))
    self=nz(A9[-1])
    got=[(dot(A9,aa6+[y9**6])-y9**7/7)/h9,
         dot(A9,h2+[y9**2*h9])/h9,dot(A9,h3+[y9**3*h9])/h9]
    assert B("-.122")<self<B("-.121")
    assert all(0 in a-b and abs(a-b)<B("1e-14")for a,b in zip(got,pred))
    print("Actual P6+g+h square live; low nine rank eight. All 84 original reads, including all three ninth high outputs.")
    from_bridge=source.lower.src/"old_bridge.py"
    b=ModuleType("old_at_new_pair")
    b.__file__=str(from_bridge)
    tx=from_bridge.read_text()
    edits=(('assert B(".21145")<rr<B(".21146")','assert B(".2422")<rr<B(".2423")'),
           ('guard=(".858",".860") if which<0 else (".452",".454")',
            'guard=(".891",".893") if which<0 else (".807",".810")'))
    for a,b0 in edits:
        assert tx.count(a)==1
        tx=tx.replace(a,b0)
    exec(compile(tx,b.__file__,"exec"),b.__dict__)
    for which in (-1,1):
        U=b.old_rows(T.a.v,T.s.v,spare[-1],which)
        assert len(U.A)==10 and all(0 not in t for t in (U.sig(U.c[-1]),U.A[-1][-1]))
        print("Actual old embedding",which,": all 200 rooted low profiles, live ranks and both literal forward restores.")
    return SimpleNamespace(T=T,H=H,A9=A9,rows=rows,spare=spare,sites=sites,weights=weights,fts=fts,
                           xp=xp,h2=h2,h3=h3,Y=Y,G=G,hh=hs,L3=L3,receiver=receiver,lam=lam)
if __name__=="__main__":
    proof()
