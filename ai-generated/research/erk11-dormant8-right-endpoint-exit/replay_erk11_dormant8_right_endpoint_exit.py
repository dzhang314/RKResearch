#!/usr/bin/env python3
"""Exclusion of the actual right endpoint-zero mask, dormant 8 / active 9. Requires python-flint 0.9.0."""
import flint
from time import monotonic
from itertools import permutations, count
F=flint.fmpq
P=flint.fmpq_poly
C=flint.fmpq_mpoly_ctx.get(('a','b','s'))
a,b,s=C.gens()
zero=C.from_dict({})
one=C.from_dict({(0,0,0):1})
d=1-b; Y=1-s
W=s*s*(s-a)**2
V=(1-s)**2*(s-d)**2
N=[[3,-32,108,-144,66],[-32,388,-1404,1956,-924],[108,-1404,5316,-7644,3696],
   [-144,1956,-7644,11256,-5544],[66,-924,3696,-5544,2772]]
def dot(l,r):return 210*sum((l[i]*N[i][j]*r[j] for i in range(5) for j in range(5)),zero)
def prim(f):return C.from_dict({(i,j,k+1):c/(k+1) for (i,j,k),c in f.to_dict().items()})
def it(f,shift=0):
 o={}
 for (i,j,k),c in f.to_dict().items():o[(i,j,0)]=o.get((i,j,0),0)+c/(k+shift+1)
 return C.from_dict(o)
def L(t):return [t**(j+1) for j in range(5)]
def R(t):return [(1-t)*t**j for j in range(5)]
def qdiv(p,g):
 q,r=divmod(p,g)
 assert r.is_zero()
 return q
C2d=flint.fmpq_mpoly_ctx.get(('a','b'))
aa,bb=C2d.gens()
one0=C2d.from_dict({(0,0):1})
zero0=C2d.from_dict({})
def dcol(f,k=0):
 return C2d.from_dict({(i,j):v for (i,j,h),v in f.to_dict().items() if h==k})
def fs(poly,u,v,n):
 return sum((dcol(poly,i)*u**i*v**(n-i) for i in range(n+1)),zero0)
def dv(f):
 if f.degrees()[1]!=0:print(f.degrees());assert False
 a0=f.to_dict()
 return P([a0.get((i,0),0) for i in range(f.degrees()[0]+1)])
def rowdot(L,R):return 210*sum((L[i]*N[i][j]*R[j] for i in range(5) for j in range(5)),zero0)
def gcdgeo(f,known):
 for t in known:
  while True:
   h=f.gcd(t)
   if h.total_degree()==0:break
   f=f//h
 return f
qp=P
def monic(f):
    return f/f[f.degree()]


def residue(p,a0,b0):
    C=flint.fmpz_mod_poly_ctx(p)
    r=lambda q:int(q.numerator)*pow(int(q.denominator),-1,p)%p
    a=C([a0])[0]
    b=C([b0])[0]
    z=C([0])[0]
    def ev(f):
        return sum((r(c)*a**i*b**j for (i,j),c in f.to_dict().items()),z)
    def spec(f):
        v=[z]*(f.degrees()[1]+1)
        for (i,j),c in f.to_dict().items():v[j]+=r(c)*a**i
        return C(v)
    return C,a,b,r,ev,spec

def good_A(F,p,a0):
    assert flint.fmpz(p).is_prime()
    C,a,b,red,ev,spec=residue(p,a0,0)
    f=C([red(q) for q in monic(F).coeffs()])
    assert f.degree()==F.degree() and f(a)==0 and f.derivative()(a)!=0
    return int(f.derivative()(a))

def detn(M):
    d=len(M)
    return sum(((-1)**sum(i>j for h,i in enumerate(ids) for j in ids[h+1:])*
        product([row[x] for row,x in zip(M,ids)]) for ids in permutations(range(d))),M[0][0]*0)

def product(xs):
    z=1
    for x in xs:z=z*x
    return z

def inv_shape(C,w,l,Qt):
  X=C.gen();h=w/2
  l0,l1=l
  L=w*l0-(l0-l1)*X
  phi=X*X*(w-X)
  Uf=Qt(h)/phi(h)
  G,rem=divmod(Qt-Uf*phi,X-h);assert rem.is_zero()
  Bf=G[0]/L[0]
  Tf=(G(w)/L(w)-Bf)/w
  Cq,r=divmod(G-(Tf*X+Bf)*L,X*(X-w));assert r.is_zero()
  Af,Wf=Cq[0],Cq[1]
  assert Cq.degree()<=1
  return Uf,Wf,Tf,Af,Bf

def interpret(C,w,c):
  Uf,Wf,Tf,Af,Bf=c
  if Af==0 or Bf==0:return None
  t=Bf/Af
  P=w*(Uf+(C.gen()-w/2)*(Tf/t-Wf))
  if P.is_zero():return None
  return t,P

def is_unit(x):return x!=0

def model(C,a,b):
    X=C.gen();Y=1-X;ze=C([0])[0];un=C([1])[0];d=1-b
    W=X**2*(X-a)**2;V=(1-X)**2*(X-d)**2
    def it(p,j=0):return sum((p[i]/(i+j+1) for i in range(p.degree()+1)),ze)
    def ip(p):return C([ze]+[p[i]/(i+1) for i in range(p.degree()+1)])
    P=ip(W);Q=it(V)-ip(V)
    H=it(P*V);CL=it(X*P*V);CR=it(X*W*Q);J=it(P*Q)
    I0,I1,I2=(it(W*V,i) for i in range(3))
    s=CR/H;z=(I2-s*I1)/(I1-s*I0);Yz=1-z
    assert all(q!=0 for q in [a,b,a-d,s,1-s,s-a,s-d,z-a,z-d,z-s,J])
    def dt(l,r):return 210*sum((l[i]*N[i][j]*r[j] for i in range(5) for j in range(5)),ze)
    D0=[un]+[ze]*4;Da=[(i+1)*a**i for i in range(5)]
    E0=[un]*5;Ed=[d**i-b*i*d**(i-1) if i else un for i in range(5)]
    LA=[a**(i+1) for i in range(5)]
    RD=[b*d**i for i in range(5)];RS=[(1-s)*s**i for i in range(5)]
    L8=[s**(i+1)-P(s)*a**(i+1)/P(a) for i in range(5)]
    r0,r1=dt(L8,E0),dt(L8,Ed)
    R11=[r0*w-r1*v for w,v in zip(Ed,E0)]
    l0,l1=dt(D0,R11),dt(Da,R11)
    L7=[l0*w-l1*v for w,v in zip(Da,D0)]
    assert all(is_unit(x) for x in [r0,r1,l0,l1]), 'live slope'
    AL=dt(LA,R11)
    AR,BR=dt(L7,RD),dt(L7,RS)
    assert AR !=0,'live weight port'
    eta=-BR/AR
    R8=[x+eta*y for x,y in zip(RS,RD)]
    D8=dt(L8,R8)
    assert D8 !=0,'live dormant diagonal'
    A_q=X*(1-X)*(X-a)*(X-d);rho=A_q(s)/D8
    M=[[it(A_q,i+j)-rho*s**(i+j) for j in range(5)] for i in range(3)]
    S0=AL*dt(D0,R8)-l0*dt(LA,R8)
    S1=AR*r0-dt(L7,E0)*dt(L8,RD)
    A1=[];A2=[];TR=[];TV=[]
    v=1-s;fl=s*s*(a-s)/a;fr=v*v*(s-d)/b
    ez=[]
    for i in range(5):
       p0,rem=divmod(Y*X**i-Q*b*d**i/Q(d),Y*(Y-b))
       assert rem.is_zero()
       ez.append(p0(z))
    ey=dt(L8,ez);ey0=dt(L7,ez)
    r70,r71=dt(L7,E0),dt(L7,Ed)
    for k in range(5):
       ALk=(a-s)*l1*(un if k==0 else ze)-l0*s*a**k
       ARk=(s-d)*r1-(1-s)*r0*d**k
       A1.append(a*l1*S0*fl*s**k-s*D8*AL*ALk)
       A2.append(b*r1*S1*fr*s**k-v*D8*AR*ARk)
       TR.append(ey*((b-Yz)*r1-Yz*r0*d**k)+r0*r1*z**k)
       TV.append(ey0*((b-Yz)*r71-Yz*r70*d**k)+r70*r71*z**k)
    return M,[A1,A2,TR,TV],(s,z,rho,eta,D8,AL,AR,l0,l1,r0,r1,r70,r71,I1-s*I0)

def cof(C,mu):
    return C([(-1)**j*detn([row[:j]+row[j+1:] for row in mu]) for j in range(5)])

def rref(rr):
    rr=[r[:] for r in rr]
    piv=[]
    for j in range(len(rr[0])):
       k=next((i for i in range(len(piv),len(rr)) if rr[i][j]!=0),None)
       if k is None:continue
       i=len(piv);rr[i],rr[k]=rr[k],rr[i]
       pp=rr[i][j];rr[i]=[u/pp for u in rr[i]]
       for k in range(len(rr)):
          if k==i:continue
          rr[k]=[a-rr[k][j]*b for a,b in zip(rr[k],rr[i])]
       piv.append(j)
    return piv,rr


from functools import reduce
from itertools import combinations
from math import gcd,lcm,comb
from time import monotonic
def mdet(rr):
    a,b,c=rr
    return a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0])

def geometry_polys():
    pp=prim(W); qq=it(V)-prim(V)
    H,S,J,I0,I1,I2=map(dcol,[it(pp*V),it(s*W*qq),it(pp*qq),it(W*V),it(s*W*V),it(s*s*W*V)])
    zd=H*I1-S*I0;zn=H*I2-S*I1
    dd=1-bb
    G=[aa,bb,aa-dd,H,J,zd,S*zd-H*zn,S,H-S,S-aa*H,S-dd*H,zn-aa*zd,zn-dd*zd,1-aa,dd,aa-bb]
    def divv(X):
        g=reduce(lambda x,y:x.gcd(y),X)
        assert not g.is_zero()
        G.append(g)
        return [x//g for x in X],g
    # Retain the exactly-known L8/H^5 homogeneity in the three paid rows.
    L8=[fs(qdiv(a**5*e-30*pp*f,s*(s-a)),S,H,3) for e,f in zip(L(s),L(a))]
    D0=[one0]+[zero0]*4; Da=[(j+1)*aa**j for j in range(5)]
    E0=[one0]*5; Ed=[dd**j-(bb*j*dd**(j-1) if j else zero0) for j in range(5)]
    vr=[bb*dd**j for j in range(5)]
    vs=[(H-S)*S**j*H**(4-j) for j in range(5)]
    vl=[aa**(j+1) for j in range(5)]
    r0,r1=rowdot(L8,E0),rowdot(L8,Ed)
    G += [r0,r1]
    R11,rg=divv([r0*x-r1*y for x,y in zip(Ed,E0)])
    l0,l1=rowdot(D0,R11),rowdot(Da,R11)
    G += [l0,l1]
    L7,lg=divv([l0*x-l1*y for x,y in zip(Da,D0)])
    A_R,B_R=rowdot(L7,vr),rowdot(L7,vs)
    R8=[A_R*x-B_R*y for x,y in zip(vs,vr)]
    DD=rowdot(L8,R8);AL=rowdot(vl,R11)
    rr=rowdot(L8,vr); u=rowdot(L7,E0)
    cL=AL*rowdot(D0,R8)-l0*rowdot(vl,R8)
    cR=A_R*r0-u*rr
    G += [A_R,DD,AL]
    As=a**0*s*(1-s)*(s-a)*(s-d)
    ints=[dcol(it(As,k)) for k in range(7)]
    ve=[H**(4-k)*S**k for k in range(5)]
    cor=[H**(2-j)*S**j for j in range(3)]
    ca=aa**5*(H-S)*(S-dd*H)*A_R
    M=[[DD*ints[j+k]-ca*cor[j]*ve[k] for k in range(5)] for j in range(3)]
    left=[aa**5*l1*ve[k]*cL+DD*AL*((aa*H-S)*l1*(one0 if k==0 else zero0)-S*l0*aa**k) for k in range(5)]
    right=[(H-S)*(S-dd*H)*r1*cR*ve[k]-DD*((S-dd*H)*r1-(H-S)*r0*dd**k) for k in range(5)]
    # The true right outer row, retaining its harmless (1-z) factor at an endpoint.
    EZ=[]
    for P0,P1 in zip(R(s),R(d)):
       EZ.append(fs(qdiv(b**5*P0-30*qq*P1,(1-s)*((1-s)-b)),zn,zd,3))
    et=rowdot(L8,EZ)
    outer=[et*((zn-dd*zd)*r1-(zd-zn)*r0*dd**k)+bb**5*r0*r1*zn**k*zd**(4-k) for k in range(5)]
    D={}
    for I in combinations(range(5),3):
       rr=[[ints[j+k] for k in I] for j in range(3)]
       A=DD*mdet(rr)
       for j,c in enumerate(cor):
          rm=rr[:];rm[j]=[ve[k] for k in I]
          A=A-ca*c*mdet(rm)
       D[I]=A
    return (H,S,zd,zn,DD,r0,r1,l0,l1,A_R,AL,rg,lg), M,(left,right,outer),D,G,(rowdot(vl,R8),rowdot(L8,vr))

def cofac(T,D):
    q=[]
    for j in range(5):
       I=[i for i in range(5) if i!=j]
       q.append(sum(((-1)**(j+3+k)*T[i]*D[tuple(I[:k]+I[k+1:])] for k,i in enumerate(I)),zero0))
    p=reduce(lambda x,y:x.gcd(y),q)
    assert not p.is_zero()
    return [x//p for x in q],p

def raw_form(q,w,l0,l1):
    h=w/2
    def ev(x):
        return sum((c*x**j for j,c in enumerate(q)),zero0)
    U=8*l0*l1*ev(h); W=w**3*l0*l1*q[4]
    T=2*(l0*ev(w)+l1*q[0]); B=-2*w*l1*q[0]
    A=w**3*l0*l1*(q[3]+3*w*q[4]/2)+U+(l0-l1)*T
    X=T*A-W*B
    p=(U*B-h*X,X)
    g=p[0].gcd(p[1]);assert not g.is_zero()
    return [x//g for x in p],g

def ints(f):
    ss=f.to_dict()
    k=lcm(*(int(v.denominator) for v in ss.values()))
    Y={k0:int(v*k) for k0,v in ss.items()}
    z=gcd(*Y.values())
    return {q:t//z for q,t in Y.items()}

def M_at(K,A):
    return K([sum((A[j]/(j-k) for j in range(k+1,A.degree()+1)),K([0])[0]) for k in range(A.degree())])


def core():
    I,M,Ts,D,G,ports=geometry_polys()
    Q=[];W=[]
    lead=lambda f:f.to_dict()[max(f.to_dict())]
    for T in Ts:
        q,w=cofac(T,D)
        if Q:
            c=lead(q[0])/lead(Q[0][0])
            assert c!=0 and all(v==c*u for v,u in zip(q,Q[0]))
        Q.append(q); W.append(gcdgeo(w,G))
    q=Q[0]
    assert [v.degrees() for v in q]==[(29,25)]*5
    gL,gR,gO=W
    assert [u.degrees() for u in W]==[(21,18),(11,10),(36,30)]
    for i,g in enumerate((gL,gR)):
        v=gcdgeo(ports[i],G)
        assert v.degrees()==g.degrees() and v.gcd(g).degrees()==g.degrees()
    assert gL.gcd(gR).total_degree()==0
    E0,E1=q[0],sum(q,zero0)
    assert E0.degrees()==(29,25) and E1.degrees()==(29,24)
    assert E0.gcd(E1).total_degree()==0
    def content(u):
        d=u.to_dict();a,b=u.degrees()
        return reduce(lambda u,v:u.gcd(v),[P([d.get((i,j),0) for i in range(a+1)]) for j in range(b+1)])
    u0,u1=[gcdgeo(qe,G) for qe in [E0,E1]]
    assert [u.degrees() for u in (u0,u1)]==[(19,16),(18,17)]
    assert u0.gcd(gL).total_degree()==0 and u1.gcd(gR).total_degree()==0
    assert all(content(u).degree()==0 for u in [gL,gR,E0,E1,u0,u1])
    print('cofactor bidegrees', [v.degrees() for v in q], 'three proportional shapes exact; two independent finite rank masks',
          [v.degrees() for v in (gL,gR,E0,E1)],flush=True)
    print('cofactor-live endpoint restrictions',u0.degrees(),u1.degrees(),flush=True)
    H,S,zd,zn,DD,r0,r1,l0,l1,AR,AL,rg,lg=I
    qr=[sum(((-1)**j*comb(k,j)*q[k] for k in range(j,5)),zero0) for j in range(5)]
    LP,cL=raw_form(q,aa,l0,l1)
    RP,cR=raw_form(qr,bb,r0,r1)
    assert [x.degrees() for x in LP+RP]==[(51,41),(51,41),(47,43),(47,43)]
    PI=LP[0]*RP[1]+LP[1]*(RP[0]+RP[1])
    assert PI.degrees()==(98,84)
    assert gcdgeo(PI,G).degrees()==PI.degrees() and content(PI).degree()==0
    A=ints(PI); p=23
    C=flint.nmod_mpoly_ctx.get(('a','b'),modulus=p)
    pi=C.from_dict({k:v%p for k,v in A.items()})
    assert pi.degrees()==PI.degrees()
    assert [(r.degrees(),h) for r,h in pi.factor()[1]]==[((98,84),1)]
    print('whole degree-preserving irreducibility modulus',p,PI.degrees(),flush=True)
    return I,M,Ts,D,G,PI,q,LP,RP

def number_field(F):
    F=monic(F)
    qone=qp([1])
    qzero=qp()
    def trim(xs):
        while xs and xs[-1].is_zero():
            xs.pop()
        return xs
    def inv(x):
        r,s=F,x
        y,z=qzero,qone
        while not s.is_zero():
            h,v=divmod(r,s)
            r,s=s,v
            y,z=z,(y-h*z)%F
        assert r.degree()==0 and r[0]!=0
        return (y/r[0])%F
    def rem(f,g):
        out=f[:]
        i=inv(g[-1])
        while len(out)>=len(g):
            shift=len(out)-len(g)
            c=(out.pop()*i)%F
            for j in range(len(g)-1):
                out[shift+j]=(out[shift+j]-c*g[j])%F
            trim(out)
        return out
    def gcd(f,g):
        while g:
            f,g=g,rem(f,g)
        assert f
        c=inv(f[-1])
        return [(x*c)%F for x in f]
    def from_biv(f):
        c=f.to_dict()
        na,nd=f.degrees()
        return trim([qp([c.get((i,j),0) for i in range(na+1)])%F for j in range(nd+1)])
    def at_biv(f,v):
        z=qzero
        for u in reversed(from_biv(f)):
            z=(z*v+u)%F
        return z
    return from_biv,at_biv,gcd

def divide_monic(R,H,F):
    assert H and H[-1]==qp([1])
    n=len(R)-len(H)
    assert n>=0
    r=R[:]
    out=[qp() for _ in range(n+1)]
    while len(r)>=len(H):
        k=len(r)-len(H)
        q=r.pop()
        out[k]=q
        for j in range(len(H)-1):
            r[j+k]=(r[j+k]-q*H[j])%F
        while r and r[-1].is_zero():r.pop()
    assert not r
    return out

def powerset_saturate(Q,guard,F,gcd):
    loops=[]
    while len(Q)>1:
        H=gcd(Q,guard)
        if len(H)==1:break
        loops.append(len(H)-1)
        Q=divide_monic(Q,H,F)
    return Q,loops

def cf_spec(f,K,z,p):
    def red(c):return int(c.numerator)*pow(int(c.denominator),-1,p)%p
    return K([K([red(c) for c in v.coeffs()])(z) for v in f])

def normalized_hull(K,Q,P,XL,w):
    X=K.gen()
    A=XL
    N=Q-P*X**2*(w-X)/w
    assert A[0]==Q(0)!=0 and N[0]==Q(0)
    rr=[K([1])[0]]
    for i in range(1,4):
        rr.append((N[i]-A[1]*rr[-1])/A[0])
    H=K(rr)
    assert H.degree()==3 and A*H==N
    return H
def project():
    p=prim(W);q=it(V)-prim(V)
    H,C2,J,I0,I1,I2=map(dcol,[it(p*V),it(s*W*q),it(p*q),it(W*V),it(s*W*V),it(s*s*W*V)])
    zD=H*I1-C2*I0;zN=H*I2-C2*I1
    G=[aa,bb,aa-(1-bb),H,J,zD,C2*zD-H*zN,C2,H-C2,
       C2-aa*H,C2-(1-bb)*H,zN-aa*zD,zN-(1-bb)*zD]
    wt=s*(1-s)
    Jgram=[flint.fmpq_mat([[F(1,(i+j+2)*(i+j+3)) for i in range(n)] for j in range(n)]).det() for n in range(1,5)]
    assert all(t>0 for t in Jgram)
    print('rational Jacobi Gram positive principal minors',list(map(str,Jgram)),flush=True)
    J4=1-14*s+56*s**2-84*s**3+42*s**4
    J5=-1+20*s-120*s**2+300*s**3-330*s**4+132*s**5
    assert all(it(wt*J4,k).is_zero() for k in range(4))
    assert all(it(wt*J5,k).is_zero() for k in range(5))
    Ai,Di=[dcol(w.compose(a,b,a)) for w in (J4,J5)],[dcol(w.compose(a,b,d)) for w in (J4,J5)]
    Si=[fs(w,C2,H,5) for w in (J4,J5)]
    pairdet=lambda v,w:v[0]*w[1]-v[1]*w[0]
    A,B,C=[gcdgeo(q,G) for q in (pairdet(Ai,Di),pairdet(Ai,Si),pairdet(Di,Si))]
    norms=[dv(A.resultant(X,'b')) for X in (B,C)]
    print('new Jacobi guards', [v.degrees() for v in (A,B,C)],'norms',[p.degree() for p in norms],
           'gcd',[(f.degree(),m) for f,m in norms[0].gcd(norms[1]).factor()[1]],flush=True)
    return [A,B,C],G,norms[0].gcd(norms[1])
def ordinary_K(C,a,b,Q,rho,l0,l1,r0,r1,s,z,sm,side):
    X=C.gen();Y=1-X;d=1-b
    if side==1:
       assert Q(1)==0 and Q(0)!=0
       t,P=interpret(C,a,inv_shape(C,a,(l0,l1),Q))
       kap=b*b*P(1-b/2)/(8*Q(1-b/2))
    else:
       assert Q(0)==0 and Q(1)!=0
       t,Pr=interpret(C,b,inv_shape(C,b,(r0,r1),Q(Y)))
       kap=8*Q(a/2)/(a*a*Pr(1-a/2))
       P=kap*Pr(Y)
    assert kap!=0
    XL=Q(0)-(Q(0)+l0*Q(a)/l1)*X/a
    XR=Q(1)-(Q(1)+r0*Q(d)/r1)*Y/b
    fL=X**2*(a-X)/a
    fR=Y**2*(X-d)/(b*kap)
    if side==1:
       hR,rag=divmod(Q-P*fR,XR)
       assert rag.is_zero() and hR(1)==1
       hL=normalized_hull(C,Q,P,XL,a)
    else:
       hL,rag=divmod(Q-P*fL,XL)
       assert rag.is_zero() and hL(0)==1
       hR=normalized_hull(C,Q(Y),(P(Y)/kap),XR(Y),b)(Y)
    E=XL*XR
    U=(E(z)/P(z)*(X-s)-E(s)/P(s)*(X-z))/(z-s)
    lam=E[2]-P[1]*U[1]
    assert E-P*U==lam*(X-s)*(X-z)
    Gam=sm*Q(z)/(a*b*kap*E(z))
    B=Q*(fL+fR)-P*fL*fR+hL*hR*U
    O=X*(X-1)*(X-a)*(X-d);MR=M_at(C,O*Q)
    rv=[]
    for x,f in [(a,-a*a/2),(d,-b*b/(2*kap))]:
        rv.append(f*(B(x)-f*Q(x))*((x-s)*MR(x)-rho*Q(s))-
                   Gam*lam*(x-s)*x*(x-1)*(Q(x)-f*P(x)))
    return rv
def repr_right(C,a,b):
    X=C.gen();d=1-b; Y=1-X;ze=C([0])[0]
    W=X**2*(X-a)**2; V=Y**2*(X-d)**2
    def it(p,j=0):return sum((p[k]/(k+j+1) for k in range(p.degree()+1)),ze)
    p=C([ze]+[W[k]/(k+1) for k in range(5)])
    v=it(V)-C([ze]+[V[k]/(k+1) for k in range(5)])
    s=it(W*v,1)/it(p*V)
    LL=[s**(i+1)-p(s)*a**(i+1)/p(a) for i in range(5)]
    k=Y*sum((sum((210*LL[i]*N[i][j] for i in range(5)),ze)*X**j for j in range(5)),C([]))
    q,rr=divmod(k,X-d);assert rr.is_zero()
    return q

def exact_H_exit(f8,anchor,opposite,H,degree):
    bs,ev,gg=number_field(f8)
    base=bs(anchor)
    kept,r=powerset_saturate(base,bs(H),f8,gg)
    assert r==[1,1,1] and len(kept)-1==7
    C,a,b,red,ev,spec=residue(17,8,0)
    assert good_A(f8,17,8)==16
    A,O=[cf_spec(r,C,a,17) for r in [kept,bs(opposite)]]
    assert [A.degree(),O.degree()]==[7,degree] and A.gcd(O).degree()==0
    print('exact H factors removed [1,1,1]; whole small remaining fibre unit, true b degree',degree,flush=True)

def checked_place(f,B,E,G,q,tag):
    p,a0,b0,da,db,deg=(61,4,54,6,41,17) if tag=='q' else (23,10,8,13,8,18)
    expected=[32,26,58,49,18],[3,26]
    if tag!='q':expected=[14,20,21,21,16],[15,9]
    C,a,b,red,ev,spec=residue(p,a0,b0)
    assert good_A(f,p,a0)==da
    bb,ee=map(spec,[B,E])
    assert [bb.degree(),ee.degree()]==[10,deg]
    assert bb.derivative()(b)==db and bb.gcd(ee)==C([-b,C([1])[0]])
    assert all(ev(u)!=0 for u in G)
    rows,ts,vals=model(C,a,b)
    s,z,rho,eta,D8,AL,AR,l0,l1,r0,r1,_,_,sm=vals
    Q=C([ev(t) for t in q]) if tag=='q' else repr_right(C,a,b)
    assert list(map(int,Q.coeffs()))==expected[0]
    assert Q(1)==0 and Q(0)!=0 and Q(1-b)!=0
    if tag=='q':
        # The literal left cofactor too is a unit shape, not merely a
        # nominal primitive profile surviving at a dead raw row.
        rr=cof(C,rows+[ts[0]])
        assert not rr.is_zero() and rr.degree()==Q.degree() and (rr%Q).is_zero()
    marks=list(map(int,ordinary_K(C,a,b,Q,rho,l0,l1,r0,r1,s,z,sm,1)))
    assert marks==expected[1]
    print('full guarded width field',tag,f.degree(),(p,a0,b0),'derivatives',da,db,
          'actual Q',expected[0],'ordinary marks',marks,flush=True)

def main():
    t=monotonic()
    I,M,Ts,D,G,PI,q,LP,RP=core()
    _,cL=cofac(Ts[0],D)
    _,cR=cofac(Ts[1],D)
    A,B=gcdgeo(cL,G),gcdgeo(cR,G)
    E=gcdgeo(sum(q,zero0),G)
    rr=dv(B.resultant(E,'b')); ss=dv(B.resultant(A,'b'))
    assert (rr.degree(),ss.degree())==(361,402)
    bags=[[(monic(u),k) for u,k in t.factor()[1]] for t in [rr,ss]]
    assert [sorted((u.degree(),k) for u,k in fs) for fs in bags]==[
        [(1,12),(8,15),(229,1)],[(1,12),(8,18),(60,1),(186,1)]]
    fr,fs=[{u.degree():u for u,k in F} for F in bags]
    assert fr[1]==fs[1]==P([0,1]) and fr[8]==fs[8]
    zz=project()[2]
    assert zz.degree()==60 and monic(zz)==fs[60]
    print('complete right endpoint projections: degree 361 / 402, exact shared Jacobi factor',flush=True)
    exact_H_exit(fr[8],B,E,G[3],17)
    exact_H_exit(fs[8],B,A,G[3],18)
    checked_place(fr[229],B,E,G,q,'q')
    checked_place(fs[186],B,A,G,q,'rank')
    print('seconds',monotonic()-t,flush=True)
if __name__=='__main__':main()
