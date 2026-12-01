"""A literal live independent proper repeat in the two-active-copy frame."""
from importlib.util import spec_from_file_location,module_from_spec
from pathlib import Path
import sys
from sympy import QQ,sqrt
from sympy.polys.fields import field
from flint import arb as A, fmpq as Q, arb_poly as P, arb_mat as M
from flint import fmpq_poly as QP,fmpq_mat as QM

PRE=Path(__file__).resolve().parent.parent/"dirk14-eight-old-two-active-copies-six-scalar"
sys.path.insert(0,str(PRE))
sp=spec_from_file_location("six",PRE/"replay.py")
six=module_from_spec(sp);sp.loader.exec_module(six)

def actual(Z,O,u,nz):
    F=six.Frame(Z,O)
    a,b=2*O,3*O
    x,y,z=O,(5*O-u)/10,(5*O+u)/10
    off=[Z,x,y,z]
    X=[Z,a,b,x,y,z,x]
    for i,v in enumerate(X[:-1]):
        for t in X[:i]:nz(v-t)
    l0=421*O/132+19*u/44
    l1=-177*O/44-19*u/44
    ha=a**3/6
    hb=nz(-ha*l1)
    eta=nz(ha*l0-hb)
    tap=(hb-b**3/6)/(a*(a-b))
    dia=b/2-a*tap/b
    trows=[[Z],[a/2,a/2],[b-dia-tap,tap,dia]]
    def ell(v):return l0+l1*v,v-O
    def row(v,Y,h,T):
        la,lb=ell(v)
        wi=[F.primitive(p,v)+h*(F.dot(p,T)-la*F.ev(p,a)-lb*F.ev(p,b))for p in F.cards(Y)]
        return [wi[0],h*la,h*lb,*wi[1:]]
    h=[v*(v*v-6*v/5+3*O/10)for v in [x,y,z]]
    hx,hy,hz=map(nz,h)
    Ax=row(x,off[:2],hx,[])
    t3=F.defj(Ax,X[:4],3)/hx
    Ay=row(y,off[:3],hy,[])
    t4=[F.defj(Ax,X[:4],4)/hx,F.defj(Ay,X[:5],4)/hy]
    Az=row(z,off,hz,[Z,Z,Z,t3])
    t5=[F.defj(r,X[:i+4],5)/v for i,(r,v) in enumerate(zip([Ax,Ay,Az],h))]
    T=lambda v:[Z,Z,Z,t3,F.interp([x,y],t4,v),F.interp([x,y,z],t5,v)]
    Aq=row(x,off,2*hx,T(x))+[Z]
    S=[Z,ha*a/2,tap*ha+dia*hb,*[eta*v for v in h],2*eta*hx]
    for v in S[1:]:nz(v)
    nz(S[-1]-S[3]);nz((S[-1]+S[3])/2)
    sqh=[Z,ha,hb,Z,Z,Z,Z]
    Rs=[F.dot(r,S)/(eta*v)for r,v in zip([Ax,Ay,Az],h)]
    Us=[F.dot(r,[v*s for v,s in zip(X,S)])/(eta*h)for r,h in zip([Ax,Ay,Az],h)]
    R0=lambda v:F.interp([x,y],Rs[:2],v)
    R1=lambda v:F.interp([x,y,z],Us,v)
    rows=[*trows,Ax,Ay,Az,Aq]
    return F,X,S,sqh,rows,T,R0,R1,eta,ell,off

def original(head,eq,nz):
    F,X,S,hs,rows,T,R0,R1,eta,ell,off=head
    eq(eta,-10*F.O/9)
    for i,r in enumerate(rows):
        assert len(r)==i+1
        eq(F.dot(r,hs),S[i])
        for k in range(3):
            eq(F.defj(r,X[:i+1],k),hs[i] if k==2 else F.Z)
        if i<3:continue
        for k,t in enumerate(T(X[i])[3:],3):
            eq(F.defj(r,X[:i+1],k),S[i]/eta*t)
        eq(F.dot(r,S),S[i]*R0(X[i]))
        eq(F.dot(r,[v*s for v,s in zip(X,S)]),S[i]*R1(X[i]))
        l=ell(X[i])
        eq(r[1],S[i]/eta*l[0])
        eq(r[2],S[i]/eta*l[1])
    eq(X[3],X[-1]);eq(rows[-1][-1],F.Z)
    nz(S[3]-S[-1])
    nz(rows[-1][3])
    C=F.hull(off)
    eq(F.primitive(C,F.O),F.Z)
    eq(F.primitive([F.Z]+C,F.O),F.Z)

def exact():
    J=QQ.algebraic_field(sqrt(5))
    K,v=field('unused',J)
    def eq(x,y):assert not x-y
    def nz(v):assert v;return v
    original(actual(K.zero,K.one,K.ground_new(J.unit),nz),eq,nz)
    print("Seven literal reverse rows in Q(sqrt(5)); all six scalar and both actual marked read families, and independent proper repeat.")

def real_head():
    def eq(x,y):assert (x-y).contains(0)
    z,o=A(0),A(1)
    v=actual(z,o,A(5).sqrt(),six.nz)
    original(v,eq,six.nz)
    return v

def scalar(head):
    F,Y,S,H,rows,T,R0,R1,eta,ell,off=head
    rho=Q(1,1000);U=Q(1,10**30)
    xx=QP([0,1])
    X=P([0,1])
    W=xx*(1-xx)*(xx-2*rho)*(xx-3*rho)
    mu=[six.qi(W*xx**j)for j in range(10)]
    G=[[mu[i+j]for j in range(5)]for i in range(5)]
    for k in range(1,6):assert QM([r[:k]for r in G[:k]]).det()>0
    v=QM(G).solve(QM([[-mu[i+5]]for i in range(5)]))
    Q0=QP([v[i,0]for i in range(5)]+[1])
    for j in range(5):assert six.qi(W*Q0*xx**j)==0
    rr=A(rho)
    known=[rr*v for v in Y[3:6]]
    height=[(S[3]+S[-1])/2,*S[4:6]]
    cof=[A(U)*v/six.nz(s)for v,s in zip(known,height)]
    C=six.hull(known)
    m=[-sum((u*v**j/six.nz(C.derivative()(v))for v,u in zip(known,cof)),F.Z)
            for j in range(3)]
    # Unitary hull and its linear pad: degrees 12 and 13.
    for k in (0,1):m.append(-sum((C[j]*m[j+k]for j in range(3)),F.Z))
    GG=M([[A(u)for u in r]for r in G])
    a=GG.solve(M([[u]for u in m]))
    T=P([A(u)for u in Q0.coeffs()])+P([a[j,0]for j in range(5)])
    assert T.degree()==5
    bins=[(17,18),(37,38),(59,60),(78,80),(93,94)]
    more=[six.bisect(lambda x:T(A(x)),Q(l,100),Q(u,100),395)for l,u in bins]
    full=[F.O,F.Z,2*rr,3*rr,*known,*more]
    assert len(full)==12
    for i,x in enumerate(full):
        for y in full[:i]:six.nz(x-y)
    B=six.hull([F.O,2*rr,3*rr])
    Om=X*B*C*T
    assert Om.degree()==12
    for k in range(2):assert six.I(Om*X**k).contains(0)
    nn=[];bw=[]
    for i,v in enumerate(full):
        L=six.hull([w for j,w in enumerate(full)if j!=i])
        n=six.nz(six.I(L))
        nn.append(n);bw.append(six.nz(n/six.nz(L(v))))
    for a,b in zip(cof,nn[4:7]):assert (a-b).contains(0)
    for k in range(14):
        assert (sum((w*F.power(v,k)for v,w in zip(full,bw)),F.Z)-F.O/(k+1)).contains(0)
    old=[bw[0],bw[2]/2,bw[3]/2]
    new=[bw[1],bw[2]/2,bw[3]/2,bw[4]/2,bw[5],bw[6],bw[4]/2,*bw[7:]]
    ss=[*S,*[A(U)*v/n for v,n in zip(more,nn[7:])]]
    N=[*[rr*v for v in Y],*more]
    assert len(new)==len(ss)==len(N)==12
    for v in old+new+ss[1:]:six.nz(v)
    for j in range(7):
        assert sum((w*s*B(v)*v**j for v,w,s in zip(N,new,ss)),F.Z).contains(0)
    six.nz(sum((w*s*B(v)*v**7 for v,w,s in zip(N,new,ss)),F.Z))
    x=(1-3*rho)/(1-2*rho)
    assert x*(x+1)*(x-1)*(3*x-2)*(16*x-5)*(5*x*x-5*x+1)*(32*x*x-32*x+7)
    six.nz(-(B*B).derivative()(more[-1]))
    print("Twelve distinct real scalar labels, 20 physical slots, all prescribed weights live, and both hull tests exactly through degree 13.")
    print("The repeat weights are actual halves with distinct heights; pooled S has precisely the seven BP6 moments.")

if __name__=="__main__":
    exact()
    scalar(real_head())
