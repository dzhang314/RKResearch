"""Exact first six reverse rows and signed degree-13 scalar attachment."""
from flint import arb as A, arb_poly as P, arb_mat as M
from flint import fmpq as Q, fmpq_poly as QP, fmpq_mat as QM,ctx
from sympy import Poly,QQ,symbols,oo
from sympy.polys.fields import field
from frame import Frame

ctx.prec=600
O,Z=A(1),A(0)
X=P([0,1])
qx=QP([0,1])
C=[-72,1092,-1142,327]

def nz(v):assert v>0 or v<0;return v
def I(a):return sum((x/(i+1)for i,x in enumerate(a.coeffs())),Z)
def qi(a):return sum((x/(i+1)for i,x in enumerate(a.coeffs())),Q(0))
def hull(xx):return P.from_roots(xx)
def signs(x):return (x>0)-(x<0)
def bisect(ev,l,u,n):
    y=signs(ev(l));assert y*signs(ev(u))==-1
    for _ in range(n):
        m=(l+u)/2;s=signs(ev(m))
        if not s:m=(2*l+u)/3;s=signs(ev(m))
        assert s
        if s==y:l=m
        else:u=m
    return A((l+u)/2,(u-l)/2)

def symbolic():
    K,z=field('z',QQ);o,w=K.one,K.zero
    F=Frame(w,o)
    d=F.three(2*o/3,3*o/2,z)
    P1=327*z**3-1142*z*z+1092*z-72
    assert d[-1]==z**3*(2*z-3)*(3*z-2)*P1/(96*(30*z*z-43*z+3)**2)
    zz=symbols('z')
    p=Poly(sum(a*zz**j for j,a in enumerate(C)),zz)
    assert p.count_roots(-oo,oo)==1 and p.gcd(p.diff()).degree()==0
    assert p.gcd(Poly(30*zz*zz-43*zz+3,zz)).degree()==0
    print("True third off-output target has the exact separated cubic factor and one real root.")

def low():
    t=bisect(QP(C),Q(7,100),Q(8,100),410)
    F=Frame(Z,O)
    Xs,rows,ss,pivs,c,t4,t5,r0,r1,g=F.three(A(Q(2,3)),A(Q(3,2)),t)
    for i,x in enumerate(Xs):
        for y in Xs[:i]:nz(x-y)
    for v in pivs+ss[3:]:nz(v)
    H=[Z,F.ha,F.hb]+[Z]*3
    for i,a in enumerate(rows):
        v=Xs[i]
        for j in (0,1,2):
            d=H[i]if j==2 else Z
            assert (F.defj(a,Xs[:i+1],j)-d).contains(0)
        assert (F.dot(a,H)-ss[i]).contains(0)
        assert (F.dot(a,[s*v for s,v in zip(H,Xs)])-v*ss[i]).contains(0)
        if i>=3:
            for j,tt in enumerate([c,F.interp(Xs[3:5],t4,v),F.interp(Xs[3:6],t5,v)],3):
                assert (F.defj(a,Xs[:i+1],j)-ss[i]*tt).contains(0)
            assert (F.dot(a,ss)-ss[i]*F.interp(Xs[3:5],r0,v)).contains(0)
            assert (F.dot(a,[s*v for s,v in zip(ss,Xs)])-ss[i]*F.interp(Xs[3:6],r1,v)).contains(0)
    assert g.contains(0)
    print("Six original causal reverse rows, both local D2 heights live, exact T=XS, and both actual off marked reads.")
    return F,Xs,rows,H,ss,pivs,c,t4,t5,r0,r1

def scalar(head):
    F,yy,_,H,ss,*_=head
    s=Q(1,1000);eta=Q(1,10**30)
    # old reflected copies 1,s,2s; terminal X=0
    p=len(yy)-3
    n=9-p
    assert p in (3,4)
    W=qx*(1-qx)*(qx-s)*(qx-2*s)
    mu=[qi(W*qx**i)for i in range(2*n)]
    G=[[mu[i+j]for j in range(n)]for i in range(n)]
    for k in range(1,n+1):
        assert QM([a[:k]for a in G[:k]]).det()>0
    v=QM(G).solve(QM([[-mu[i+n]]for i in range(n)]))
    T0=QP([v[i,0]for i in range(n)]+[1])
    assert all(qi(W*T0*qx**i)==0 for i in range(n))
    rx=[A(s)*y for y in yy[3:]]
    C=hull(rx)
    nums=[A(eta)*v/nz(h) for v,h in zip(rx,ss[3:])]
    m=[-sum((u*v**j/nz(C.derivative()(v))for u,v in zip(nums,rx)),Z)for j in range(p)]
    m.append(-sum((C[i]*m[i]for i in range(p)),Z))
    Gp=M([[A(mu[i+j])for j in range(p+1)]for i in range(p+1)])
    nz(Gp.det())
    c=Gp.solve(M([[u]for u in m]))
    T=P([A(v)for v in T0.coeffs()])+P([c[i,0]for i in range(p+1)])
    assert T.degree()==n
    br=([(13,14),(29,31),(48,50),(67,68),(83,84),(94,95)] if p==3
        else [(17,18),(37,38),(59,60),(78,80),(93,94)])
    tail=[bisect(lambda x:T(A(x)),Q(l,100),Q(u,100),400)for l,u in br]
    phys=[A(s)*v for v in yy]
    B=hull([O,A(s),A(2*s)])
    full=[O,*phys,*tail]
    assert len(full)==13
    for i,u in enumerate(full):
        for v in full[:i]:nz(u-v)
    Om=X*B*C*T
    assert Om.degree()==13 and I(Om).contains(0)
    cofs=[]
    mass=[]
    for i,u in enumerate(full):
        cardinal_num=hull([x for j,x in enumerate(full)if i!=j])
        c=nz(I(cardinal_num))
        cofs.append(c);mass.append(c/nz(cardinal_num(u)))
    for i,c in enumerate(nums,4):
        assert (cofs[i]-c).contains(0)
    for k in range(14):
        assert (F.dot(mass,[F.power(x,k)for x in full])-O/(k+1)).contains(0)
    w=[mass[1],mass[2]/2,mass[3]/2,*mass[4:]]
    bold=[mass[0],mass[2]/2,mass[3]/2]
    lX=phys+tail
    sn=[*ss,*[A(eta)*u/nz(cofs[4+p+i])for i,u in enumerate(tail)]]
    assert all(nz(v)for v in w+bold+sn[3:])
    assert len(w)==len(lX)==len(sn)==12 and len(bold)==3
    for k in range(8):
        assert F.dot(w,[t*nz0*t0**k for t,nz0,t0 in
               zip(sn,[B(x) for x in lX],lX)]).contains(0)
    old_ratio=(1-2*s)/(1-s)
    r=old_ratio
    assert r*(r+1)*(r-1)*(3*r-2)*(16*r-5)*(5*r*r-5*r+1)*(32*r*r-32*r+7)
    sig=-(B*B).derivative()
    nz(sig(tail[-1]))
    print("Thirteen distinct signed scalar labels exactly through degree 13; both old/new overlaps live on each side.")
    print(n,"simple real filler roots, eight true diffuse BP7 moments for constant cofactor, live restore divisor.")
    return F,A(s),lX,w,bold,sn,B,tail

if __name__=='__main__':
    symbolic()
    scalar(low())
