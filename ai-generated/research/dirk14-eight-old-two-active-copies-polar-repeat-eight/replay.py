"""A separated polar fourth and genuinely independent immediately repeated row."""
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
    x,y,z=O/2,O/2-u/14,O/2+u/14
    off=[Z,x,y,z]
    X=[Z,a,b,x,y,z,O,O]
    for i,v in enumerate(X[:-1]):
        for t in X[:i]:nz(v-t)
    l0=649*O/720-77*u/2160
    l1=-503*O/120+77*u/1080
    ha=a**3/6
    hb=nz(-ha*l1)
    eta=nz(ha*l0)
    tap=(hb-b**3/6)/(a*(a-b))
    dia=b/2-a*tap/b
    trows=[[Z],[a/2,a/2],[b-dia-tap,tap,dia]]
    def ell(v):return l0+l1*v,v
    def row(v,Y,h,T):
        la,lb=ell(v)
        wi=[F.primitive(p,v)+h*(F.dot(p,T)-la*F.ev(p,a)-lb*F.ev(p,b))for p in F.cards(Y)]
        return [wi[0],h*la,h*lb,*wi[1:]]
    h=[v*(1-5*v+5*v*v)for v in [x,y,z]]
    hx,hy,hz=map(nz,h)
    Ax=row(x,off[:2],hx,[])
    t3=F.defj(Ax,X[:4],3)/hx
    Ay=row(y,off[:3],hy,[])
    t4=[F.defj(Ax,X[:4],4)/hx,F.defj(Ay,X[:5],4)/hy]
    Az=row(z,off,hz,[Z,Z,Z,t3])
    t5=[F.defj(r,X[:i+4],5)/v for i,(r,v) in enumerate(zip([Ax,Ay,Az],h))]
    T=lambda v:[Z,Z,Z,t3,F.interp([x,y],t4,v),F.interp([x,y,z],t5,v)]
    Ap=row(O,[*off,O],-2*O/3,T(O))
    Aq=row(O,[*off,O],-4*O/3,T(O))+[Z]
    S=[Z,ha*a/2,tap*ha+dia*hb,*[eta*v for v in h],-2*eta/3,-4*eta/3]
    for v in S[1:]:nz(v)
    nz(S[-1]-S[-2]);nz((S[-1]+S[-2])/2)
    sqh=[Z,ha,hb,Z,Z,Z,Z,Z]
    Rs=[F.dot(r,S)/(eta*v)for r,v in zip([Ax,Ay,Az],h)]
    Us=[F.dot(r,[v*s for v,s in zip(X,S)])/(eta*h)for r,h in zip([Ax,Ay,Az],h)]
    R0=lambda v:F.interp([x,y],Rs[:2],v)
    R1=lambda v:F.interp([x,y,z],Us,v)
    rows=[*trows,Ax,Ay,Az,Ap,Aq]
    return F,X,S,sqh,rows,T,R0,R1,eta,ell,off

def original(head,eq,nz):
    F,X,S,hs,rows,T,R0,R1,eta,ell,off=head
    nz(eta)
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
    eq(X[-2],X[-1]);eq(rows[-1][-1],F.Z)
    nz(S[-2]-S[-1])
    nz(rows[-1][-2])
    C=F.hull(off)
    eq(F.primitive(F.mul(C,[-F.O,F.O]),F.O),F.Z)
    t=T(F.O);la,lb=ell(F.O)
    assert len(C)==5
    Q=F.mul(C,[-F.O,F.O])
    eq(F.dot(Q,t)-la*F.ev(Q,X[1])-lb*F.ev(Q,X[2]),F.Z)

def exact():
    J=QQ.algebraic_field(sqrt(21))
    K,v=field('unused',J)
    def eq(x,y):assert not x-y
    def nz(v):assert v;return v
    original(actual(K.zero,K.one,K.ground_new(J.unit),nz),eq,nz)
    print("Eight literal reverse rows in Q(sqrt(21)); a separated polar fourth and independent proper repeat pay all actual low reads.")

def real_head():
    def eq(x,y):assert (x-y).contains(0)
    z,o=A(0),A(1)
    v=actual(z,o,A(21).sqrt(),six.nz)
    original(v,eq,six.nz)
    return v

def scalar(head):
    F,Y,S,H,rows,T,R0,R1,eta,ell,off=head
    rho=Q(1,1000);rr=A(rho)
    xx=QP([0,1]);X=P([0,1])
    W=xx*(1-xx)*(xx-2*rho)*(xx-3*rho)*(xx-rho)
    mu=[six.qi(W*xx**j)for j in range(9)]
    known=[rr*v for v in Y[3:6]]
    C=six.hull(known)
    Ly=six.hull(Y[3:6])
    m=[sum((y**(j+1)/six.nz(s*Ly.derivative()(y))for y,s in zip(Y[3:6],S[3:6])),
           F.Z)*rr**j for j in range(3)]
    mat=M([[*[A(u)for u in mu[j:j+4]],m[j]]for j in range(3)]
           +[[six.I(P([A(v)for v in W.coeffs()])*C*X**(j+i))for i in range(4)]+[F.Z]
              for j in range(2)])
    rhs=M([[-A(mu[j+4])]for j in range(3)]
           +[[-six.I(P([A(v)for v in W.coeffs()])*C*X**(4+j))]for j in range(2)])
    a=mat.solve(rhs);six.nz(mat.det())
    T=P([a[j,0]for j in range(4)]+[F.O])
    U=six.nz(rr*a[4,0])
    bins=[(31,32),(55,56),(77,78),(92,93)]
    more=[six.bisect(lambda x:T(A(x)),Q(l,100),Q(h,100),410)for l,h in bins]
    full=[F.O,F.Z,2*rr,3*rr,*known,rr,*more]
    assert len(full)==12
    for i,x in enumerate(full):
        for y in full[:i]:six.nz(x-y)
    B=six.hull([F.O,2*rr,3*rr])
    Om=X*B*C*(X-rr)*T
    for j in range(2):assert six.I(Om*X**j).contains(0)
    nn=[];bw=[]
    for i,v in enumerate(full):
        L=six.hull([w for j,w in enumerate(full)if j!=i])
        n=six.nz(six.I(L))
        nn.append(n);bw.append(six.nz(n/six.nz(L(v))))
    for j,(v,s) in enumerate(zip(known,S[3:6]),4):assert (nn[j]-v*U/six.nz(s)).contains(0)
    for k in range(14):
        assert (sum((w*F.power(v,k)for v,w in zip(full,bw)),F.Z)-F.O/(k+1)).contains(0)
    sp=rr*U/nn[7]
    portion=six.nz((sp-S[6])/six.nz(S[7]-S[6]))
    six.nz(F.O-portion)
    old=[bw[0],bw[2]/2,bw[3]/2]
    new=[bw[1],bw[2]/2,bw[3]/2,*bw[4:7],bw[7]*(1-portion),bw[7]*portion,*bw[8:]]
    ss=[*S,*[U*v/n for v,n in zip(more,nn[8:])]]
    N=[*[rr*v for v in Y],*more]
    assert len(new)==len(ss)==len(N)==12
    for v in old+new+ss[1:]:six.nz(v)
    for j in range(7):
        assert sum((w*s*B(v)*v**j for v,w,s in zip(N,new,ss)),F.Z).contains(0)
    six.nz(sum((w*s*B(v)*v**7 for v,w,s in zip(N,new,ss)),F.Z))
    x=(1-3*rho)/(1-2*rho)
    assert x*(x+1)*(x-1)*(3*x-2)*(16*x-5)*(5*x*x-5*x+1)*(32*x*x-32*x+7)
    six.nz(-(B*B).derivative()(more[-1]))
    print("Exact signed degree-13 attachment on 12 distinct sites and 20 physical slots, with two genuine live weights at the repeated proper label.")
    print("All four filler sites and cardinal, diffuse, overlap-share, repeat-share, and restoration nonzero guards passed.")

if __name__=="__main__":
    exact()
    scalar(real_head())
