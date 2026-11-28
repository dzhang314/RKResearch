#!/usr/bin/env python3
"""Terminal-inexact dual affine rank marks with independent field-place checks.
Standalone; requires python-flint 0.9.0.
"""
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

def ordinary_extension(C,a,b,Q,rho,l0,l1,r0,r1,s,z,sm):
    # An actual mark on the first-pool curve, with a rational expression
    # defined off the curve for the exact nondivisibility argument.
    X=C.gen();Y=1-X;d=1-b
    assert Q(0)!=0 and Q(1)!=0
    U=inv_shape(C,a,(l0,l1),Q)
    L=interpret(C,a,U); assert L is not None
    t,P=L
    kappa=b*b*P(1-b/2)/(8*Q(1-b/2))
    XL=Q(0)-(Q(0)+l0*Q(a)/l1)*X/a
    XR=Q(1)-(Q(1)+r0*Q(d)/r1)*Y/b
    fL=X**2*(a-X)/a
    fR=Y**2*(X-d)/(b*kappa)
    def tri(q,v):
        c=[C([1])[0]]
        for j in range(1,4):c.append((v[j]-q[1]*c[-1])/q[0])
        return C(c)
    hL=tri(XL,Q-P*fL)
    hR=tri(XR(Y),(Q-P*fR)(Y))(Y)
    assert XL*hL==Q-P*fL and XR*hR==Q-P*fR  # true at the selected witness
    E=XL*XR
    U=(E(z)/P(z)*(X-s)-E(s)/P(s)*(X-z))/(z-s)
    lam=E[2]-P[1]*U[1]
    assert E-P*U==lam*(X-s)*(X-z)  # check on-curve interpolation
    Gam=sm*Q(z)/(a*b*kappa*E(z))
    B=Q*(fL+fR)-P*fL*fR+hL*hR*U
    O=X*(X-1)*(X-a)*(X-d)
    MR=M_at(C,O*Q)
    out=[]
    for x,f in [(a,-a*a/2),(d,-b*b/(2*kappa))]:
        out.append(f*(B(x)-f*Q(x))*((x-s)*MR(x)-rho*Q(s))-
                   Gam*lam*(x-s)*x*(x-1)*(Q(x)-f*P(x)))
    return out


class QQPoly:
    def __call__(self,arg):return flint.fmpq_poly(arg)
    def gen(self):return flint.fmpq_poly([0,1])
QQP=QQPoly()
def measured(C,a,b,Q,check=True,return_geom=False):
    _,_,(s,z,rho,eta,D8,AL,AR,l0,l1,r0,r1,_,_,sm)=model(C,a,b)
    X=C.gen();Y=1-X;D=1-b;co=C([1])[0];ze=co*0
    den=[a,b,a-D,s,1-s,z,1-z,z-s,s-a,s-D,z-a,z-D,l0,l1,r0,r1,Q(0),Q(1),Q(s),Q(z),sm]
    assert all(r!=0 for r in den)
    L=interpret(C,a,inv_shape(C,a,(l0,l1),Q));R=interpret(C,b,inv_shape(C,b,(r0,r1),Q(Y)))
    assert L is not None and R is not None
    tl,P=L;tr,PR=R
    # Use the same off-curve extension as the actual ordinary marks.
    kappa=b*b*P(1-b/2)/(8*Q(1-b/2))
    assert kappa!=0 and all(P(t)!=0 for t in [s,z,a/2,1-b/2])
    XL=Q(0)-(Q(0)+l0*Q(a)/l1)*X/a
    XR=Q(1)-(Q(1)+r0*Q(D)/r1)*Y/b
    fL=X**2*(a-X)/a; fR=Y**2*(X-D)/(b*kappa)
    def tri(q,v):
        c=[co]
        for j in range(1,4):c.append((v[j]-q[1]*c[-1])/q[0])
        return C(c)
    hL=tri(XL,Q-P*fL)
    hR=tri(XR(Y),(Q-P*fR)(Y))(Y)
    assert hL.degree()==hR.degree()==3
    if check:
        assert XL*hL==Q-P*fL and XR*hR==Q-P*fR
        assert P==kappa*PR(Y)
    E=XL*XR
    U=(E(z)/P(z)*(X-s)-E(s)/P(s)*(X-z))/(z-s)
    lam=E[2]-P[1]*U[1]
    if check:assert E-P*U==lam*(X-s)*(X-z)
    assert E(z)!=0
    Gam=sm*Q(z)/(a*b*kappa*E(z))
    B=Q*(fL+fR)-P*fL*fR+hL*hR*U
    Hleft=hL/hL[3]
    Hright=hR/hR[3]
    c=Hleft(0)*(-Hright(1))
    assert hL(0)==hR(1)==1
    assert c!=0
    gamma=c*Gam
    D_s=Hleft*Hright*(X-s)*(X-z)
    O=X*(X-1)*(X-a)*(X-D)
    MR=M_at(C,O*Q)
    marks=[]
    for xx,f in [(a,-a*a/2),(D,-b*b/(2*kappa))]:
        marks.append(f*(B(xx)-f*Q(xx))*((xx-s)*MR(xx)-rho*Q(s))-
                      Gam*lam*(xx-s)*xx*(xx-1)*(Q(xx)-f*P(xx)))
    def it(p,j=0):return sum((p[i]/(i+j+1) for i in range(p.degree()+1)),ze)
    def ip(p):return C([ze]+[p[i]/(i+1) for i in range(p.degree()+1)])
    def inverse_small(A,B):
        aa,bb=B,A%B;u,v=C([ze]),C([co])
        while not bb.is_zero():
            q,r=divmod(aa,bb);aa,bb=bb,r;u,v=v,(u-q*v)%B
        assert aa.degree()==0 and aa[0]!=0
        z=u/aa[0];assert (A*z)%B==C([co])
        return z
    W=X**2*(X-a)**2;V=(1-X)**2*(X-D)**2
    p=ip(W);r=it(V)-ip(V)
    H=it(p*V);C1=it(p*V,1);C2=it(W*r,1);J=it(p*r)
    assert H*s==C2 and C1-C2==J
    Fs,Fz=Q(s)/P(s),Q(z)/P(z)
    b9=gamma*P(s)**2/((s-a)*(s-D)*D_s.derivative()(s)*Q(s))
    Vlz=W(z)+a*(z-a)*Fz
    Vrz=V(z)-b*(z-D)*kappa*Fz
    Vrs=V(s)-b*(s-D)*kappa*Fs
    b10=sm/((z-s)*Vlz*Vrz)
    if check:
        assert b10==gamma*P(z)**2/((z-a)*(z-D)*D_s.derivative()(z)*Q(z))
    p9=-p(a)*Fs*l0*hL(s)/(s*AL)
    p10=J*Vlz/sm
    ws,wz=b9*p9,b10*p10
    alpha=ws*Vrs-(C1-z*H)/(s-z)
    req=Hright*(X-1)*(X-D)
    linear=it(p*req)-ws*req(s)-wz*req(z)
    term=(MR(1)-rho*Q(s)/(1-s))/((1-a)*(1-D)*Q(1))
    assert term!=0 and all(req.derivative()(v)!=0 for v in [1,D])
    mu=[it(p,j)-ws*s**j-wz*z**j for j in range(5)]
    Hp=C([sum((req[j]*mu[j-1-i] for j in range(i+1,6)),ze) for i in range(5)])
    U17=Hp(1)/req.derivative()(1);Ud=Hp(D)/req.derivative()(D)
    fc=-b*b/(2*kappa)
    Qd=Q(D);coh=gamma/((D-a)*D_s(D))
    nu,m=coh*P(D),coh*Qd
    Wd=MR(D)-rho*Q(s)/(D-s);Wr=D*(D-1)*(D-a)
    if Qd!=0:
        mass=(Wd/Wr+coh*P(D)**2)/Qd
        branch=0
    else:
        g=(B(D)-fc*Qd)/(Qd-fc*P(D))
        bg=(m-fc*nu)/(g*(g-fc));bf=(nu-bg*g)/fc
        assert bf*bg!=0
        mass=bf+bg
        branch=1
    det=mass*m-nu**2
    if check:assert det==coh*Wd/Wr!=0, 'right ordinary pair determinant'
    pf=ws*(fR(s)-Fs)+wz*(fR(z)-Fz)-it(p*fR)
    S_pair=(Ud**2*m-2*Ud*pf*nu+pf**2*mass)/det
    den=(X-1)**2*(X-D)*P**2
    num=Hp**2*(X-a)*Hleft*(X-s)*(X-z)*Q
    SP=(((num%Hright)*inverse_small(den,Hright))%Hright)[2]/gamma
    total=ws**2/b9+wz**2/b10+U17**2/term+S_pair+SP
    ms=it(p*p)
    data=marks,[alpha,linear,total,ms,total-ms,rho,p9,p10,ws,wz,term,S_pair,SP,co*branch], p, Hp
    if return_geom:return data,(s,z,sm,D_s,Hleft,Hright,l0,l1,r0,r1,a,b,P,Q,XL,XR,fL,fR,kappa)
    return data

def mod_mpoly(p,f,C):
    return C.from_dict({k:int(v.numerator)*pow(int(v.denominator),-1,p)%p for k,v in f.to_dict().items()})
def q_eval(C,q,a,b):
    return C([f(a,b) for f in q])

def vanishing_redundant_pair():
    """The two actual off-diagonals at 10 do not give a width determinant."""
    I,_,_,_,G,_=geometry_polys()
    H,S,zd,zn,DD,r0,r1,l0,l1,AR,AL,rg,lg=I
    dd=1-bb
    pp=prim(W);qq=it(V)-prim(V)
    J=dcol(it(pp*qq))
    # Tz times a^5 zD^3. sm=zD/H
    Tz=[fs(qdiv(a**5*e-30*pp*f,s*(s-a)),zn,zd,3)+30*zn*(zn-aa*zd)*J*H*aa**(j+1)
        for j,(e,f) in enumerate(zip(L(s),L(a)))]
    VS=[(H-S)*S**j*H**(4-j) for j in range(5)]
    VR=[bb*dd**j for j in range(5)]
    E0=[one0]*5;Ed=[dd**j-(bb*j*dd**(j-1) if j else zero0) for j in range(5)]
    R11=[(r0*x-r1*y)//rg for x,y in zip(Ed,E0)]
    Da=[(j+1)*aa**j for j in range(5)]; D0=[one0]+[zero0]*4
    L7=[(l0*x-l1*y)//lg for x,y in zip(Da,D0)]
    BR=rowdot(L7,VS)
    R8=[AR*x-BR*y for x,y in zip(VS,VR)]
    det=rowdot(D0,R8)*rowdot(Tz,R11)-rowdot(D0,R11)*rowdot(Tz,R8)
    assert det.is_zero()
    print("exactly zero determinant of two calibrated forward row-10 equations",flush=True)

def live_cross():
    d=1-bb
    D0=[one0]+[zero0]*4; Da=[(i+1)*aa**i for i in range(5)]
    E0=[one0]*5; Ed=[d**i-bb*i*d**(i-1) if i else one0 for i in range(5)]
    return rowdot(D0,E0)*rowdot(Da,Ed)-rowdot(D0,Ed)*rowdot(Da,E0)

def q_exact_at(a,b,Q):
    return QQP([sum((x*F(a)**i*F(b)**j for (i,j),x in u.to_dict().items()),F(0)) for u in Q])

def jacobian(p,a,b,Pi,Q,expect,der,raw_der):
    C,x,y,red,ev,sp=residue(p,a,b)
    raw=lambda a,b:measured(QQP,F(a),F(b),q_exact_at(a,b,Q),check=False)[0]
    m0=raw(a,b)
    dx=[red((v-u)/p) for v,u in zip(raw(a+p,b),m0)]
    dy=[red((v-u)/p) for v,u in zip(raw(a,b+p),m0)]
    assert list(map(red,m0))==expect
    assert [dx,dy]==raw_der
    dp=[int(ev(Pi.derivative(i))) for i in range(2)]
    assert dp==der
    j=[(dp[0]*v-dp[1]*u)%p for u,v in zip(dx,dy)]
    return j


def inverse_small(C,A,B):
    u,v=C([0]),C([1]);aa,bb=B,A%B
    while not bb.is_zero():
      q,r=divmod(aa,bb);aa,bb=bb,r;u,v=v,(u-q*v)%B
    assert aa.degree()==0 and aa[0]!=0
    z=u/aa[0];assert (A*z)%B==C([1]);return z
def reverse_rank(C,a,b,Q,fit):
    (s,z,sm,Ds,HL,HR,l0,l1,r0,r1,a,b,P,Q,XL,XR,fL,fR,kap)=fit
    _,_,(_,_,rho,eta,D8,AL,AR,_,_,_,_,_,_,_)=model(C,a,b)
    X=C.gen();Y=1-X;d=1-b;co=C([1])[0];ze=co*0
    def it(p,j=0):return sum((p[i]/(i+j+1) for i in range(p.degree()+1)),ze)
    def ip(p):return C([ze]+[p[i]/(i+1) for i in range(p.degree()+1)])
    W=X**2*(X-a)**2;V=(1-X)**2*(X-d)**2
    pr=ip(W);r=it(V)-ip(V);J=it(pr*r)
    hL=HL/HL(0);hR=HR/HR(1)
    Fs=Q(s)/P(s);Fz=Q(z)/P(z)
    Gam=sm*Q(z)/(a*b*kap*XL(z)*XR(z));gamma=-HL(0)*HR(1)*Gam
    b8=1/D8
    b9=gamma*P(s)**2/((s-a)*(s-d)*Ds.derivative()(s)*Q(s))
    p9=-pr(a)*Fs*l0*hL(s)/(s*AL)
    r8=r(s)+eta*r(d)
    r9=J/(b9*p9)
    rs=b8*r8+b9*r9
    KS=X*(X-a)*HL
    ml=it(r*KS)-rs*KS(s)
    mu=[it(r,j)-rs*s**j for j in range(5)]
    Ur=C([sum((KS[j]*mu[j-1-i] for j in range(i+1,6)),ze) for i in range(5)])
    vals=[Ur(0)/KS.derivative()(0),Ur(a)/KS.derivative()(a)]
    Ua,Up=vals
    Om=X*(X-1)*(X-a)*(X-d)
    MR=M_at(C,Om*Q)
    b1=(MR(0)+rho*Q(s)/s)/((-a*d)*Q(0))
    r1actual=Ua/b1
    etaA=rs*fL(s)-b9*r9*Fs-it(r*fL)
    fc=-a*a/2
    Wd=MR(a)-rho*Q(s)/(a-s);Wr=a*(a-1)*(a-d)
    k=gamma/((a-d)*Ds(a))
    mass0=Q(a)
    nu,m=k*P(a),k*Q(a)
    branch=0
    if mass0!=0:
      mass=(Wd/Wr+k*P(a)**2)/Q(a)
    else:
      E=XL*XR
      U=(E(z)/P(z)*(X-s)-E(s)/P(s)*(X-z))/(z-s)
      Bt=Q*(fL+fR)-P*fL*fR+hL*hR*U
      g=(Bt(a)-fc*Q(a))/(Q(a)-fc*P(a));bg=(m-fc*nu)/(g*(g-fc));bf=(nu-bg*g)/fc
      assert bf*bg!=0
      mass=bf+bg
      branch=1
    det=mass*m-nu**2
    assert det==k*Wd/Wr
    MP=(Up**2*m-2*Up*etaA*nu+etaA**2*mass)/det
    den=X**2*(X-a)*P**2
    num=Ur**2*(X-d)*HR*(X-s)*(X-z)*Q
    SL=(((num%HL)*inverse_small(C,den,HL))%HL)[2]/gamma
    T=b8*r8**2+b9*r9**2+Ua**2/b1+MP+SL
    m0=it(r*r)
    kernel=1/b1-36
    diff=(T-m0)*kernel-(r1actual-r(0))**2
    return [int(z) for z in [diff,T,m0,kernel,(r1actual-r(0)),b1,r8,r9,rs,ml,co*branch]]



def ortho_end(K,a,b,Q,data,geo):
   dd=1-b;s=geo[0];z=geo[1];Hr=geo[5];X=K.gen()
   marks,vs,P,Hp=data
   rho=vs[5];b17=vs[10]
   D1=(1-dd)*Hr(1);u=Hp(1)/D1
   MR=M_at(K,X*(X-1)*(X-a)*(X-dd)*Q)
   b1=(MR(0)+rho*Q(s)/s)/((-a*dd)*Q(0))
   assert b1!=0
   return [u/b17-P(1),1-36*(b1+b17)+1260*b1*b17,b1,b17]
def inexact_aff(K,a,b,Q,h=None):
    _,_,(s,z,rho,eta,D8,AL,AR,l0,l1,r0,r1,_,_,sm)=model(K,a,b)
    X=K.gen();Y=1-X;d=1-b;un=K([1])[0];ze=un*0
    def I(p):return sum((p[i]/(i+1) for i in range(p.degree()+1)),ze)
    def ip(p):return K([ze]+[p[i]/(i+1) for i in range(p.degree()+1)])
    W=X**2*(X-a)**2;V=Y**2*(X-d)**2
    pp=ip(W);pr=I(V)-ip(V);J=I(pp*pr)
    XL=Q(0)-(Q(0)+l0*Q(a)/l1)*X/a
    XR=Q(1)-(Q(1)+r0*Q(d)/r1)*Y/b
    Uf,Wf,Tf,Af,Bf=inv_shape(K,b,(r0,r1),Q(Y))
    assert Bf!=0
    Om=X*(X-1)*(X-a)*(X-d)
    MR=M_at(K,Om*Q)
    qS=I(X*(1-X)*(X-a)*(X-d)*Q)
    assert qS==rho*Q(s)
    B17=(MR(1)-qS/(1-s))/((1-a)*b*Q(1))
    Wd=MR(d)-qS/(d-s);OmD=d*(d-1)*(d-a)
    F0s=pp(a)*l0*sm*Q(z)/(a*b*s*AL*(s-a)*(s-z)*XL(z)*XR(z))
    F0z=J/(b*(z-s)*XR(z))
    right=Y*Y*(X-d)/b
    # This is κ times the true pF-weight on right plateau.
    eta_d=-F0s*XR(s)/(s-d)+J/(b*(z-s)*(z-d))-I(pp*right)
    myk=K([36,-630,3360,-7560,7560,-2772])
    def calc(h):
      hR=-2*((Y-b/2)*(b*r0-(r0-r1)*Y)+h*Y*(Y-b)*(Y-b/2))/(b*b*r0)
      PR=b*(Uf+(Y-b/2)*(Tf*h-Wf))
      alpha=F0s*PR(s)
      beta=-F0z*PR(z)
      eps=(I((X-d)*pp*hR)-alpha-beta)/(b*B17)-pp(1)
      assert hR(d)==-r1/r0 and hR(1)==1
      wd=(I((X-1)*pp*hR)-alpha*(s-1)/(s-d)-beta*(z-1)/(z-d))/((d-1)*hR(d))
      P0=OmD*(Q(d)*wd-PR(d)*eta_d)/Wd
      mark=eps*(myk(s)+eta*myk(d))+6*eta*(P0-pp(d))-6*pp(s)
      return [mark,eps,wd,P0,eta,eta_d,Q(d),Wd]
    M0=calc(ze)
    M1=[u-v for u,v in zip(calc(un),M0)]
    tr=Af/Bf if h is None else h
    ans=calc(tr)
    assert ans==[u+v*tr for u,v in zip(M0,M1)]
    return ans,M0,M1,tr
def check(K,a,b,Q,fit,geom,ans):
   X=K.gen();d=1-b;s=geom[0];z=geom[1];P=geom[12];FR=geom[17];kap=geom[18]
   m,rows,pp,Hp=fit
   rho=rows[5];ws,wz=rows[8:10]
   orr=ortho_end(K,a,b,Q,fit,geom)
   HR=geom[5]
   KR=HR*(X-1)*(X-d)
   wd=Hp(d)/KR.derivative()(d)
   I=lambda f:sum((f[j]/(j+1) for j in range(f.degree()+1)),K([0])[0])
   eta=ws*(FR(s)-Q(s)/P(s))+wz*(FR(z)-Q(z)/P(z))-I(pp*FR)
   assert [orr[0],wd,kap*eta]==[ans[1],ans[2],ans[5]]
def left_aff(K,a,b,Q,h=None):
    _,_,(s,z,rho,eta,D8,AL,AR,l0,l1,r0,r1,_,_,sm)=model(K,a,b)
    X=K.gen();Y=1-X;d=1-b;un=K([1])[0];ze=un*0
    def I(p):return sum((p[i]/(i+1) for i in range(p.degree()+1)),ze)
    def ip(p):return K([ze]+[p[i]/(i+1) for i in range(p.degree()+1)])
    W=X**2*(X-a)**2;V=Y**2*(X-d)**2
    pp=ip(W);pr=I(V)-ip(V);J=I(pp*pr)
    XL=Q(0)-(Q(0)+l0*Q(a)/l1)*X/a
    U,Wf,T,A,B=inv_shape(K,a,(l0,l1),Q)
    assert B!=0
    Om=X*(X-1)*(X-a)*(X-d)
    MR=M_at(K,Om*Q)
    qS=I(X*(1-X)*(X-a)*(X-d)*Q)
    assert qS==rho*Q(s)
    b1=(MR(0)+qS/s)/(-a*d*Q(0))
    DD=1/b1-36
    Wa=MR(a)-qS/(a-s);Om_a=a*(a-1)*(a-d)
    fs=X*X*(a-X)/a
    R8=(pr(s)+eta*pr(d))/D8
    cS=J*s*AL/(pp(a)*l0*Q(s))
    et=R8*fs(s)+cS*XL(s)-I(pr*fs)
    myk=K([36,-630,3360,-7560,7560,-2772])
    def calc(tt):
       hL=-2*((X-a/2)*(a*l0-(l0-l1)*X)+tt*X*(X-a)*(X-a/2))/(a*a*l0)
       P=a*(U+(X-a/2)*(T*tt-Wf))
       measure=R8*hL(s)-cS*P(s)
       assert hL(a)==-l1/l0 and hL(0)==1
       wr0=(I((X-a)*pr*hL)-(s-a)*measure)/(-a)
       epsR=wr0/b1-pr(0)
       wr_a=(I(X*pr*hL)-s*measure)/(a*hL(a))
       r0a=Om_a*(Q(a)*wr_a-P(a)*et)/Wa
       mark=DD*(pp(s)*(r0a-pr(a))-pp(a)*eta*pr(d))+epsR*(pp(s)*myk(a)-pp(a)*myk(s))
       return [mark,epsR,wr_a,r0a,R8,et,Q(a),Wa,DD]
    M0=calc(ze);M1=[u-v for u,v in zip(calc(un),M0)]
    tr=A/B if h is None else h
    out=calc(tr)
    assert out==[u+v*tr for u,v in zip(M0,M1)]
    return out,M0,M1,tr

def endpoint_cross(K,a,b,Q,efo,ero,DD):
    _,_,(s,z,rho,eta,D8,AL,AR,l0,l1,r0,r1,_,_,sm)=model(K,a,b)
    d=1-b;X=K.gen();Y=1-X;ze=K([0])[0]
    def I(p):return sum((p[i]/(i+1) for i in range(p.degree()+1)),ze)
    def ip(p):return K([ze]+[p[i]/(i+1) for i in range(p.degree()+1)])
    p=ip(X**2*(X-a)**2)
    VR=Y**2*(X-d)**2
    r=I(VR)-ip(VR)
    K0=K([36,-630,3360,-7560,7560,-2772])
    return efo*(DD*eta*r(d)+ero*K0(s))-6*p(s)*ero

def independent_left_direct(K,a,b,Q,state,geom,L,rv):
    X=K.gen();Y=1-X;d=1-b;s=geom[0];HL=geom[4]
    _,reads,p,_=state
    V=Y**2*(X-d)**2
    ze=K([0])[0]
    def it(f):return sum((f[i]/(i+1) for i in range(f.degree()+1)),ze)
    rr=it(V)-K([ze]+[V[i]/(i+1) for i in range(V.degree()+1)])
    J=it(p*rr)
    sPool=K([rv[8]])[0]
    fL=X**2*(a-X)/a
    # Compute the a share by a distinct degree-four Lagrange rule.
    kvar=X*HL
    wa=(it(rr*kvar)-sPool*kvar(s))/kvar(a)
    fa=sPool*fL(s)-(J/reads[6])*Q(s)/geom[12](s)-it(rr*fL)
    assert wa==L[2] and fa==L[5]

def main():
    t=monotonic()
    I,M,Ts,D,G,Pi,q,*_=core()
    H,S,zD,zN,*_=I
    g2=geometry_polys()
    GL,GR=[gcdgeo(u,g2[-2]) for u in g2[-1]]
    walls=G+[zN,zN-zD,live_cross(),GL,GR]
    rows=[
       ((37,30,10),[3,7],[0,35],[35,16],[[36,11],[0,34]],[16,15],
         [9,13,16,2,29,0,28,2,11],(34,31,35),[29,25,34,31,4,34,28,33],(7,29,25),21),
       ((29,10,14),[20,14],[13,0],[20,22],[[17,2],[7,24]],[27,1],
         [11,19,25,6,2,15,12,21,11],(23,8,13),[9,5,8,22,11,11,8,2],(22,28,13),14),
       ((47,39,22),[34,25],[0,0],[31,27],[[28,31],[30,10]],[33,37],
         [24,24,44,22,39,26,41,4,46],(7,38,19),[12,41,33,11,37,38,0,10],(15,45,25),43),
    ]
    for w,cs,ma,dp,dm,jc,L,LC,R,RC,cr in rows:
        C,a,b,red,ev,sp=residue(*w)
        assert ev(Pi)==0 and all(ev(g)!=0 for g in walls)
        assert list(map(lambda v:int(ev(v)),[GL,GR]))==cs
        Q=C([ev(v) for v in q])
        state,g=measured(C,a,b,Q,return_geom=True)
        if w[0]!=47:
           assert g[3].gcd(g[3].derivative()).degree()==0
        rr=reverse_rank(C,a,b,Q,g)
        fa,fc,fd,tauR=inexact_aff(C,a,b,Q)
        la,lc,ld,tauL=left_aff(C,a,b,Q)
        check(C,a,b,Q,state,g,fa)
        independent_left_direct(C,a,b,Q,state,g,la,rr)
        assert list(map(int,la))==L and tuple(map(int,[lc[0],ld[0],tauL]))==LC
        assert list(map(int,fa))==R and tuple(map(int,[fc[0],fd[0],tauR]))==RC
        assert rr[3:5]==[int(la[-1]),int(la[1])]
        assert la[-1]*la[1]*fa[1]!=0
        assert list(map(int,state[0]))==ma and jacobian(*w,Pi,q,ma,dp,dm)==jc
        assert endpoint_cross(C,a,b,Q,fa[1],la[1],la[-1])==cr
        assert fa[0]*la[0]!=0
        print("strict terminal-inexact rank comparison",w,"contents",cs,"ordinary",ma,"Jac",jc,
           "left",L,"left affine",LC,"right",R,"right affine",RC,"cross",cr,flush=True)
    print("exact inexact dual affine rank replay; seconds %.3f"%(monotonic()-t),flush=True)
if __name__=="__main__":main()
