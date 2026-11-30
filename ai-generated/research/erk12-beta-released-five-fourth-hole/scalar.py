"""Exact scalar pA bridge with four causal donors and a single e-hole."""
from hole import *
from pole import ibro
from gate import sol
def fp(a):return F(str(a))
def tpoly(a):return list(map(fp,co(a)))
def ptrim(p):
    t=list(p)
    while t and not t[-1]:t.pop()
    return t
def plus(a,b):
    return ptrim([(a[i]if i<len(a)else F(0))+(b[i]if i<len(b)else F(0))
                  for i in range(max(len(a),len(b)))])
def mul(a,b):
    r=[F(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):r[i+j]+=x*y
    return ptrim(r)
def scale(a,k):return ptrim([v*k for v in a])
def rem(a,b):
    a=ptrim(a);b=ptrim(b);ret=[F(0)]*max(0,len(a)-len(b)+1)
    while len(a)>=len(b):
        j=len(a)-len(b);u=a[-1]/b[-1]
        ret[j]=u
        for i,v in enumerate(b):a[i+j]-=u*v
        a=ptrim(a)
    return ptrim(ret),a
def nod(v):
    out=[F(1)]
    for z in v:out=mul(out,[-z,F(1)])
    return out
def diff(p):return [p[j]*j for j in range(1,len(p))]
def invmod(a,b):
    N=len(b)-1
    r=[]
    for j in range(N):
        q=rem([F(0)]*j+a,b)[1];r.append(q+[F(0)]*(N-len(q)))
    return sol([list(x)for x in zip(*r,strict=True)],[F(1)]+[F(0)]*(N-1))
def ell(p):
    return sum(v/Q((j+1)*(j+2))for j,v in enumerate(p))
def scalar():
    x,y,Ix,P0=orient()
    j4=tpoly(J);j3,res=rem(j4,[-y,F(1)]);assert not res
    R5=[F(0)]+j4
    WR=tpoly(wm(D,lambda p:sum(v/Q((j+1)*(j+2))for j,v in enumerate(co(p)))))
    qb0=pol(WR,F(0))/diff(tpoly(D))[0]
    qe=pol(WR,fp(E))/pol(diff(tpoly(D)),fp(E))
    qy=pol(WR,y)/pol(diff(tpoly(D)),y)
    assert qb0==Q(1,42)and qe==Q(64,525)
    assert all(not ell([F(0)]*j+tpoly(D))for j in range(5))
    assert p0(D)/D.eval(1)==Q(1,42)
    # Choose fixed rational scales. The actual C4 and P5 need no trial
    # weights; each is a root polynomial prescribed by residue matching.
    lc=fp(Q(1,10**10))
    s0=fp(Q(11,50))
    K=scale(nod([fp(Q(21,50)),fp(Q(67,100))]),lc)
    L2=[lc*Q(1,100000)]
    L3=mul([-y,F(1)],L2)
    den=mul(mul([-x,F(1)],[F(1),F(-1)]),WR)
    R2=rem(mul([fp(-2*E),F(2)],invmod(den,j3)),j3)[1]
    c4=plus(mul([-s0,F(1)],j3),scale(R2,lc))
    b6=mul(nod([x,y]),c4)
    P51=mul(mul([F(1),F(-1)],[F(1),F(-1)]),L2)
    p5=scale(plus(mul(K,j3),scale(P51,fp(Q(1,2)))),1/lc)
    N=mul(b6,p5);dyn=diff(N)
    assert len(c4)==5 and len(p5)==6 and N[-1]==1
    verify=plus(mul(mul(c4,[-x,F(1)]),mul([F(1),F(-1)],WR)), [fp(2*E)*lc,-2*lc])
    assert not rem(verify,j3)[1]
    assert not pol(N,y)
    assert pol(N,F(0)) and pol(dyn,y) and pol(diff(R5),y)
    pzero=qb0-pol(L3,F(0))/(diff(R5)[0]*pol(N,F(0)))
    by=qy/(1-y)-pol(diff(L3),y)/(pol(diff(R5),y)*pol(dyn,y))
    bE=qe/(1-E)
    assert pzero and by and bE
    cv=lambda a:[pol([QF(str(u.a[i]))for i in range(12)],Ix)for u in a]
    FF=lambda z:cv([z])[0]
    yy=FF(y);xx=FF(x)
    early,tail=[],[]
    cr=[('21/100','23/100'),('8/100','9/100'),('73/100','74/100'),('91/100','92/100')]
    pr=[('8/100','9/100'),('41/100','43/100'),('66/100','68/100'),('73/100','74/100'),('91/100','92/100')]
    jr=[('8/100','9/100'),('73/100','74/100'),('91/100','92/100')]
    broad=lambda p,boxes:[ibro(cv(p),QF(l),QF(u),130)for l,u in boxes]
    early,tail,rj=broad(c4,cr),broad(p5,pr),broad(j3,jr)
    merged=[xx,yy,I(QF(0)),I(QF(1)),I(QF(str(E))),*early,*tail,*rj]
    assert all((q-v).sign()for i,q in enumerate(merged)for v in merged[i+1:])
    assert all(pol(cv(dyn),u).sign()for u in early+tail)
    assert FF(pzero).sign()and FF(by).sign()
    m0=QF(str(qe.a[0]));mE=QF(str(E))
    def psi(roots):
        pp=[I(QF(1))]
        for w in roots:
            rr=[I(QF(0))]*(len(pp)+1)
            for j,u in enumerate(pp):
                rr[j]-=w*u;rr[j+1]+=u
            pp=rr
        return sum(u*(QF(1,(j+1)*(j+2))-m0*mE**j)for j,u in enumerate(pp))
    pts=[I(QF(0)),xx,yy]
    moments=[psi(pts+early[:k])for k in (1,2,3,3,4)]
    assert all(v.sign()for v in moments)
    log('Exact scalar pA gate with four oriented early and five oriented tail roots:',
        [r.show()for r in early], [r.show()for r in tail])
    log('Definite nonzero output correction moments:',[r.show()for r in moments])
    log('True nonzero initial/y weights:',FF(pzero).show(),FF(by).show())
    return dict(m=co(P0), x=x, y=y,C4=c4,P5=p5,N=N,R5=R5,L3=L3,K=K,p0=pzero,by=by,bE=bE,q0=qb0)
if __name__=='__main__':scalar()
