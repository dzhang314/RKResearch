#!/usr/bin/env python3
"""Exhaustive exact-terminal dormant-eight width exit, using physical endpoint pure geometry.
Standalone; requires python-flint 0.9.0 and its bundled public FLINT library.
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

import ctypes as ct
from pathlib import Path
import flint
from time import monotonic
_LIB=None;_wired={}
def get_lib():
 global _LIB
 if _LIB is None:
  root=Path(flint.__file__).resolve().parent.parent
  cand=list((root/'python_flint.libs').glob('libflint*.so*'))
  assert len(cand)==1, cand
  _LIB=ct.CDLL(str(cand[0]))
 return _LIB
_CRT_W=ct.c_ulong;_CRT_L=ct.c_long;_CRT_Ptr=ct.c_void_p;_CRT_V=ct.POINTER(_CRT_W)
def api(name,restype,*args):
 if name in _wired:return _wired[name]
 f=getattr(get_lib(),name);f.restype=restype;f.argtypes=list(args);_wired[name]=f
 return f
def as_arrays(D):
 da=max(i for i,j in D)
 db=max(j for i,j in D)
 arr=[[0]*(da+1) for j in range(db+1)]
 for (i,j),c in D.items():arr[j][i]=int(c)
 return arr
def in_mod(A,p):
 return [[int(c)%p for c in r] for r in A]
def native_eval_interpolate(AA,BB,p):
 aa,bb=in_mod(AA,p),in_mod(BB,p)
 m,n=len(aa)-1,len(bb)-1
 pA,pB=flint.nmod_poly(aa[-1],p),flint.nmod_poly(bb[-1],p)
 if pA.is_zero() or pB.is_zero():return None
 d=(len(aa[0])-1)*n+(len(bb[0])-1)*m
 N=d+1
 # At most deg(pA)+deg(pB) forbidden evaluation points; only use
 # specializations preserving both b degrees to match Sylvester values.
 assert N+pA.degree()+pB.degree()<p
 xs=[]
 for k in range(N+pA.degree()+pB.degree()):
  if pA(k)!=0 and pB(k)!=0:
   xs.append(k)
   if len(xs)==N:break
 assert len(xs)==N
 sx=(_CRT_W*N)(*xs);sy=(_CRT_W*N)()
 init=api('nmod_poly_init',None,_CRT_Ptr,_CRT_W)
 clear=api('nmod_poly_clear',None,_CRT_Ptr)
 fit=api('nmod_poly_fit_length',None,_CRT_Ptr,_CRT_L)
 setc=api('nmod_poly_set_coeff_ui',None,_CRT_Ptr,_CRT_L,_CRT_W)
 getc=api('nmod_poly_get_coeff_ui',_CRT_W,_CRT_Ptr,_CRT_L)
 ev=api('nmod_poly_evaluate_nmod_vec_fast',None,_CRT_V,_CRT_Ptr,_CRT_V,_CRT_L)
 it=api('nmod_poly_interpolate_nmod_vec_fast',None,_CRT_Ptr,_CRT_V,_CRT_V,_CRT_L)
 res=api('nmod_poly_resultant',_CRT_W,_CRT_Ptr,_CRT_Ptr)
 ln=api('nmod_poly_length',_CRT_L,_CRT_Ptr)
 # Larger than the public struct; use only public functions, without
 # relying on FLINT's internal coefficient-array field layout.
 work=[]
 def new(reserve=0):
   u=ct.create_string_buffer(256)
   init(u,p);work.append(u)
   if reserve:fit(u,reserve)
   return u
 try:
   a,b,out=new(m+1),new(n+1),new(N)
   def ev_all(ss):
      z=[]
      for coeff in ss:
        poly=new(len(coeff))
        for j,c in enumerate(coeff):setc(poly,j,c)
        rr=(_CRT_W*N)()
        ev(rr,poly,sx,N)
        z.append(rr)
      return z
   AV,BV=ev_all(aa),ev_all(bb)
   for k in range(N):
       for j,v in enumerate(AV):setc(a,j,v[k])
       for j,v in enumerate(BV):setc(b,j,v[k])
       sy[k]=res(a,b)
   it(out,sx,sy,N)
   return [int(getc(out,j)) for j in range(ln(out))]
 finally:
   for z in work:clear(z)
def mpoly_result(A,B,p):
 C=flint.nmod_mpoly_ctx.get(('a','b'),modulus=p)
 a=C.from_dict({k:v%p for k,v in A.items()})
 b=C.from_dict({k:v%p for k,v in B.items()})
 z=a.resultant(b,'b')
 if z.is_zero():return []
 xs=z.to_dict()
 return [int(xs.get((i,0),0)) for i in range(z.degrees()[0]+1)]

def norm(A,B,label,cap=60):
    now=monotonic()
    W,V=map(ints,(A,B))
    AA,BB=map(as_arrays,(W,V))
    ma,mb=A.degrees();na,nb=B.degrees()
    D=ma*nb+na*mb
    H=sum(abs(v) for v in W.values())**nb * sum(abs(v) for v in V.values())**mb
    M=1;R=[0]*(D+1);k=0
    for p in count((1<<60)+39,2):
       if not flint.fmpz(p).is_prime():continue
       out=native_eval_interpolate(AA,BB,p)
       if out is None:continue
       inv=pow(M,-1,p)
       R=[r+M*(((out[j] if j<len(out) else 0)-r)*inv%p) for j,r in enumerate(R)]
       M*=p;k+=1
       if M>2*H:break
       if monotonic()-now>cap:raise TimeoutError('explicit small CRT cap')
    assert M>2*H
    r=[x-M if 2*x>M else x for x in R]
    assert all(abs(x)<=H for x in r)
    C=flint.fmpz_poly(r)
    print('small active outer endpoint exact norm',label,'degree',C.degree(), 'degree bound',D,
          'height bits',H.bit_length(),'CRT primes',k,'modulus bits',M.bit_length(),'seconds',monotonic()-now,flush=True)
    return C

def checked_small(f,A,B,guard,steps,w,degs):
    bs,ev,gg=number_field(f)
    X=bs(A)
    Y=X[:]
    if guard is not None:
       Y,run=powerset_saturate(X,bs(guard),f,gg)
       assert run==steps
    else: assert steps==[]
    if len(Y)==1:
       assert w is None and degs is None
       print('whole exact guard saturation',f.degree(),steps,'anchor becomes a unit over Q(a)',flush=True)
       return
    p,a0,da=w
    C,a,b,red,ev,sp=residue(p,a0,0)
    assert good_A(f,p,a0)==da
    R,S=[cf_spec(x,C,a,p) for x in [Y,bs(B)]]
    assert (len(X)-1,len(Y)-1,R.degree(),S.degree())==degs
    assert R.gcd(S).degree()==0
    print('full simple small factor mode',f.degree(),w,'degrees',degs,'guard removals',steps,'whole gcd 1',flush=True)

def whole(f,A,B,p,a0,b0,da,db):
    C,a,b,red,ev,sp=residue(p,a0,b0)
    assert good_A(f,p,a0)==da
    U,V=map(sp,(A,B))
    assert U.degree()==A.degrees()[1]
    assert U.derivative()(b)==db and U.gcd(V)==C([-b,C([1])[0]])
    return C,a,b,red,ev,sp

def kernel_cross(G):
    dd=1-bb
    D0=[one0]+[zero0]*4
    Da=[(r+1)*aa**r for r in range(5)]
    E0=[one0]*5
    Ed=[dd**r-(bb*r*dd**(r-1) if r else zero0) for r in range(5)]
    dot=rowdot
    K=dot(D0,E0)*dot(Da,Ed)-dot(D0,Ed)*dot(Da,E0)
    return gcdgeo(K,G[:16])


def axes():
    Z,M,T,D,G,PI,q,LP,RP=core()
    H,S,zd,zn,*_=Z
    K0,MM,TT,DD,GG,PS=geometry_polys()
    R=gcdgeo(PS[1],GG)
    L=gcdgeo(PS[0],GG)
    assert R.degrees()==(11,10) and L.degrees()==(21,18)
    return Z,M,T,D,G,PI,q,LP,RP,R,L

def exact_transfer(f,A,B,E,n,p,a0,b0,da,db):
    RR=dv(A.resultant(E,'b'))
    assert RR.degree()==n and (RR%f).is_zero()
    C,a,b,red,ev,sp=whole(f,A,B,p,a0,b0,da,db)
    U,V,E0=map(sp,[A,B,E])
    assert E0.degree()==E.degrees()[1] and V.degree()==B.degrees()[1]
    assert U.gcd(E0)==C([-b,C([1])[0]])
    print("exact auxiliary transfer",f.degree(),"projection degree",n,
          "width/a-derivative/b-derivative",(p,a0,b0,da,db),
          "full b degrees",(U.degree(),V.degree(),E0.degree()),flush=True)
    return C,a,b,red,ev,sp


def norm_as_rational(A,E,tag):
    u,v=map(ints,[A,E])
    p=1152921504606847009
    assert native_eval_interpolate(as_arrays(u),as_arrays(v),p)==mpoly_result(u,v,p)
    R=norm(A,E,tag,cap=110)
    return P([int(x) for x in R.coeffs()])

def exact_anchor_ingress(f,A,B,E,aux,p,a0,b0,da,db):
    assert (aux%f).is_zero()
    C,a,b,red,ev,sp=whole(f,A,B,p,a0,b0,da,db)
    U,V,E0=map(sp,[A,B,E])
    assert U.degree()==18 and V.degree()==84 and E0.degree()==E.degrees()[1]
    assert U.gcd(E0)==C([-b,C([1])[0]])
    print("exact auxiliary migration",f.degree(),"projection degree",aux.degree(),
          "width and derivatives",(p,a0,b0,da,db),"b degrees",(U.degree(),V.degree(),E0.degree()),flush=True)
    return C,a,b,red,ev,sp


def live_cross():
    d=1-bb
    D0=[one0]+[zero0]*4; Da=[(i+1)*aa**i for i in range(5)]
    E0=[one0]*5; Ed=[d**i-bb*i*d**(i-1) if i else one0 for i in range(5)]
    return rowdot(D0,E0)*rowdot(Da,Ed)-rowdot(D0,Ed)*rowdot(Da,E0)

def global_mass_num(q,G,H,S):
 d=1-bb
 Z=(s-a)*(s-(1-b))
 I0=[dcol(it((s-1)*Z,k)) for k in range(5)]
 I1=[dcol(it((s-1)*Z,k+1)) for k in range(5)]
 J1=[dcol(it(s*Z,k)) for k in range(5)]
 J2=[dcol(it(s*Z,k+1)) for k in range(5)]
 q0=q[0];q1=sum(q,zero0)
 n0=sum((q[j]*(H*I1[j]-S*I0[j]) for j in range(5)),zero0)
 n1=sum((q[j]*(H*J2[j]-S*J1[j]) for j in range(5)),zero0)
 d0=S*aa*d*q0;d1=(H-S)*(1-aa)*bb*q1
 B0=n0.gcd(d0);B1=n1.gcd(d1)
 n0,d0=n0//B0,d0//B0; n1,d1=n1//B1,d1//B1
 print('endpoint weight numerators/denominators',[f.degrees() for f in [n0,d0,n1,d1]],flush=True)
 out=d0*d1-36*(n0*d1+n1*d0)+1260*n0*n1
 out=gcdgeo(out,G+[q0,q1])
 print('endpoint mass gate degrees',out.degrees(),flush=True)
 return n0,d0,n1,d1,out

def data():
  t=monotonic()
  I,M,T,D,G,PI,q,LP,RP=core()
  H,S,zd,zn,DD,r0,r1,l0,l1,AR,AL,rg,lg=I
  d=1-bb
  N_0=[36,-630,3360,-7560,7560,-2772]
  K0=sum((v*s**i for i,v in enumerate(N_0)),zero)
  K1=sum((v*(1-s)**i for i,v in enumerate(N_0)),zero)
  def sym_ev(P,x):
    return sum((dcol(P,j)*x**j for j in range(6)),zero0)
  K_a,K_d,HHK_s=[[sym_ev(F,x) for F in [K0,K1]] for x in [aa,d,zero0]]
  HHK_s=[fs(F,S,H,5) for F in [K0,K1]]
  un=one0;ze=zero0
  D0=[un]+[ze]*4;Da=[(j+1)*aa**j for j in range(5)]
  L7=[(l0*x-l1*y)//lg for x,y in zip(Da,D0)]
  vs=[(H-S)*S**j*H**(4-j) for j in range(5)]
  B_R=rowdot(L7,vs)
  wp5=fs(prim(W),S,H,5)
  left=[wp5*Ka-(aa**5/30)*Ks for Ka,Ks in zip(K_a,HHK_s)]
  right=[AR*Ks-B_R*Kd for Ks,Kd in zip(HHK_s,K_d)]
  raw=left[0]*right[1]-left[1]*right[0]
  print('new exact terminal geometric width determinant raw bideg',raw.degrees(),flush=True)
  assert not raw.is_zero()
  Wd=gcdgeo(raw,G+[zn,zn-zd,live_cross()])
  print('new raw deflated bideg',Wd.degrees(),'seconds',monotonic()-t,flush=True)
  factors=Wd.factor()[1]
  print('new independent geometry factors',[(U.degrees(),m) for U,m in factors],flush=True)
  print('each actual individual width reading',[(f.degrees(),gcdgeo(f,G).degrees()) for f in left+right],flush=True)
  return left,right,Wd,factors,(I,M,T,D,G,PI,q,LP,RP)
def full_data():
  L,R,T,TF,old=data()
  I,_,_,_,G,Pi,q,*_=old
  H,S,zd,zn,*_=I
  # Divide the common live factor from each entire row, not a possibly zero pivot.
  def primitive_row(X):
     g=X[0].gcd(X[1])
     f=gcdgeo(g,G+[zn,zn-zd,live_cross()])
     u=g//f
     print('exact row common factor raw / unsaturated',g.degrees(),f.degrees(),flush=True)
     return [v//u for v in X]
  L,R=primitive_row(L),primitive_row(R)
  assert not (L[0]*R[1]-L[1]*R[0]).is_zero()
  n0,d0,n1,d1,Phi=global_mass_num(q,G,H,S)
  HL=gcdgeo(6*n0*L[0]-(d0-36*n0)*L[1],G+[zn,zn-zd,live_cross()])
  HR=gcdgeo(6*n0*R[0]-(d0-36*n0)*R[1],G+[zn,zn-zd,live_cross()])
  HL1=gcdgeo((d1-36*n1)*L[0]-6*n1*L[1],G+[zn,zn-zd,live_cross()])
  HR1=gcdgeo((d1-36*n1)*R[0]-6*n1*R[1],G+[zn,zn-zd,live_cross()])
  print('separate width condition degrees Phi/left b1/right b1/left b17/right b17',
       [f.degrees() for f in [Phi,HL,HR,HL1,HR1]],flush=True)
  print('common factors with the geometric determinant',[(f.gcd(T).degrees()) for f in [Phi,HL,HR,HL1,HR1]],flush=True)
  return L,R,T,TF,old,(n0,d0,n1,d1,Phi),(HL,HR,HL1,HR1)

def mod_norm(A,B,tag):
    u,v=map(ints,[A,B])
    p=1152921504606847009
    assert native_eval_interpolate(as_arrays(u),as_arrays(v),p)==mpoly_result(u,v,p)
    return norm(A,B,tag,cap=205)

def exact_small_fibre(f,A,B,Pi,g,steps,site,degs,gcd_after):
    p,a0,da=site
    bs,ev,gg=number_field(f)
    a,b,c=map(bs,[A,B,Pi])
    assert [len(x)-1 for x in (a,b,c)]==[29,34,84]
    a1,st=powerset_saturate(a,bs(g),f,gg)
    assert st==steps and len(a1)-1==degs[0]
    C,u,_,red,ev,sp=residue(p,a0,0)
    assert good_A(f,p,a0)==da
    X,Y,Z=[cf_spec(q,C,u,p) for q in [a1,b,c]]
    assert [i.degree() for i in (X,Y,Z)]==degs
    d=X.gcd(Y)
    assert d.degree()==gcd_after and d.gcd(Z).degree()==0
    print("exact saturated whole terminal field",f.degree(),site,"removals",steps,
          "b degrees",degs,"gcd pair/triple",gcd_after,0,flush=True)

def whole_unit_fibre(f,A,B,Pi,site,degs,pair_degree):
    p,a0,da=site
    C,a,_,red,ev,sp=residue(p,a0,0)
    assert good_A(f,p,a0)==da
    X,Y,Z=map(sp,[A,B,Pi])
    assert X.degree()==A.degrees()[1]==29
    assert [j.degree() for j in (X,Y,Z)]==degs
    g=X.gcd(Y)
    assert g.degree()==pair_degree and g.gcd(Z).degree()==0
    print("whole guarded terminal gcd unit",f.degree(),site,"b degrees",degs,
          "gcd pair/triple",pair_degree,0,flush=True)

def main():
    t=monotonic()
    L,R,A,AF,old,mass,cuts=full_data()
    I,_,_,_,G,Pi,q,*_=old
    n0,d0,n1,d1,Phi=mass
    assert len(AF)==1 and AF[0][0].degrees()==(36,29) and AF[0][1]==1
    assert [x.degrees() for x in L+R]==[(14,8),(14,8),(22,21),(22,21)]
    assert all(x.gcd(y).degrees()==(0,0) for x,y in [L,R])
    B=cuts[0]
    assert [u.degrees() for u in [A,B,Pi,Phi]]==[(36,29),(43,34),(98,84),(64,56)]
    H,S,zD,zN,*_=I
    N=mod_norm(A,B,"terminal pure geometry with true left endpoint weight")
    assert N.degree()==2401
    F0=[(monic(P([int(y) for y in u.coeffs()])),m) for u,m in N.factor()[1]]
    assert sorted((f.degree(),m) for f,m in F0)==[(1,138),(8,2),(8,132),(12,1),(12,2),(12,2),(15,1),
                                                (20,2),(40,1),(57,2),(60,1),(132,1),(215,1),(515,1)]
    FF={(f.degree(),m,0 if (f.degree(),m)!=(12,2) else f[11]):f for f,m in F0}
    assert FF[1,138,0]==P([0,1])
    for key,g,st,site,degs,pair in [
        ((8,132,0),H,[1]*11,(19,13,4),[18,34,83],0),
        ((12,1,0),G[4],[1],(37,7,30),[28,34,84],0),
        ((12,2,F(-144,25)),zD,[1],(17,12,12),[28,33,80],1),
        ((12,2,F(-1442,275)),S,[1],(29,19,6),[28,34,84],0),
        ((15,1,0),S-aa*H,[1],(17,6,6),[28,34,84],0)]:
      exact_small_fibre(FF[key],A,B,Pi,g,st,site,degs,pair)
    for key,site,degs,pair in [
        ((8,2,0),(31,13,30),[29,34,81],1),
        ((20,2,0),(17,11,16),[29,34,84],2),
        ((40,1,0),(19,3,2),[29,34,84],1),
        ((60,1,0),(31,7,1),[29,34,82],1),
        ((132,1,0),(17,5,3),[29,34,84],1),
        ((215,1,0),(23,10,17),[29,34,82],1),
        ((515,1,0),(19,16,11),[29,34,84],1)]:
      whole_unit_fibre(FF[key],A,B,Pi,site,degs,pair)

    # The multiplicity-two degree57 factor is exactly a forbidden right slope,
    # proved by an exact auxiliary norm and matching the whole simple b branch.
    E=G[16]
    assert E.degrees()==(12,6)
    auxiliary=mod_norm(A,E,"auxiliary actual right initial slope")
    assert auxiliary.degree()==540
    RR=P([int(x) for x in auxiliary.coeffs()])
    f=FF[57,2,0]
    assert (RR%f).is_zero()
    C,a,b,red,ev,sp=residue(37,22,14)
    assert good_A(f,37,22)==5
    X,Y,Z,T=map(sp,[A,B,Pi,E])
    assert [g.degree() for g in (X,Y,Z,T)]==[29,34,84,6]
    assert X.derivative()(b)==1
    assert X.gcd(Y).gcd(Z)==X.gcd(T)==C([-b,C([1])[0]])
    print("exact whole slope migration degree57, mult2",(37,22,14),"derivatives",(5,1),
          "primary and auxiliary degrees",(29,34,84,6),flush=True)
    print("exhaustive exact-terminal dormant-eight exit; seconds %.3f"%(monotonic()-t),flush=True)

if __name__=="__main__":main()
