#!/usr/bin/env python3
"""Exhaustive calibrated singleton aliases with the two half-clock carriers in the dormant-eight ERK11 chart.
Requires python-flint 0.9.0 and the bundled public FLINT library. Standalone and cache-free.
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

def whole(f,A,B,p,a0,b0,da,db):
    C,a,b,red,ev,sp=residue(p,a0,b0)
    assert good_A(f,p,a0)==da
    U,V=map(sp,(A,B))
    assert U.degree()==A.degrees()[1]
    assert U.derivative()(b)==db and U.gcd(V)==C([-b,C([1])[0]])
    return C,a,b,red,ev,sp

def norm_as_rational(A,E,tag):
    u,v=map(ints,[A,E])
    p=1152921504606847009
    assert native_eval_interpolate(as_arrays(u),as_arrays(v),p)==mpoly_result(u,v,p)
    R=norm(A,E,tag,cap=110)
    return P([int(x) for x in R.coeffs()])

def live_cross():
    d=1-bb
    D0=[one0]+[zero0]*4; Da=[(i+1)*aa**i for i in range(5)]
    E0=[one0]*5; Ed=[d**i-bb*i*d**(i-1) if i else one0 for i in range(5)]
    return rowdot(D0,E0)*rowdot(Da,Ed)-rowdot(D0,Ed)*rowdot(Da,E0)

def exact_small(f,A,Pi,guard,sat,place,ex,md):
    bs,ev,gg=number_field(f)
    X,Y=map(bs,[A,Pi])
    assert [len(v)-1 for v in [X,Y]]==ex
    Z0,st=(X,[]) if guard is None else powerset_saturate(X,bs(guard),f,gg)
    assert st==sat and len(Z0)-1==md[0]
    p,a0,der=place
    C,a,b,red,ev,sp=residue(p,a0,0)
    assert good_A(f,p,a0)==der
    S,T=map(lambda v:cf_spec(v,C,a,p),(Z0,Y))
    assert [S.degree(),T.degree()]==md and S.gcd(T).degree()==0
    print("whole opposite-root small factor",f.degree(),place,"exact/residue degrees",ex,md,
          "removed",sat,"gcd unit",flush=True)

def opposite_anchors():
    I,_,_,_,G,Pi,q,*_=core()
    H,S,zD,zN,Dh,r0,r1,l0,l1,AR,AL,rg,lg=I
    t=geometry_polys()
    GL,GR=[gcdgeo(v,t[-2]) for v in t[-1]]
    d=1-bb
    y=lambda x:sum((q[i]*x**i for i in range(5)),zero0)
    Qa,Qd=y(aa),y(d)
    flags=[*G,GL,GR,live_cross(),zN,zD-zN,q[0],sum(q,zero0),Qa,Qd]
    raw=[(aa-d)*r1*y(one0)-(1-aa)*r0*Qd,(aa-d)*l1*q[0]-d*l0*Qa]
    traces=[
        [(0,(1,0)),(1,(0,1)),(1,(0,1)),(9,(3,2)),(16,(11,6)),(17,(11,10)),(20,(10,7))],
        [(0,(1,0)),(0,(1,0)),(1,(0,1)),(7,(2,2)),(9,(3,2)),(17,(11,10)),(19,(8,7)),(20,(10,7))]]
    cuts=[]
    for j,f in enumerate(raw):
        removed=[]
        for i,g in enumerate(flags):
            while True:
                h=f.gcd(g)
                if h.total_degree()==0:break
                f=f//h
                removed.append((i,h.degrees()))
        assert removed==traces[j]
        cuts.append(f)
    assert [f.degrees() for f in raw+cuts]==[(42,35),(44,35),(6,8),(8,6)]
    return I,G+[GL,GR],Pi,q,cuts,flags

def strip(blob,flags):
    out=[]
    for j,t in enumerate(flags):
        while True:
            g=blob.gcd(t)
            if g.total_degree()==0:break
            blob//=g
            out.append((j,g.degrees()))
    return blob,out

def half_chord_line(q,w):
    ev=lambda x:sum((q[i]*x**i for i in range(5)),zero0)
    A=w**3*ev(one0/2); C=(2*w-1)*ev(w/2)
    raw=[C-w*A,2*A-2*C]
    g=raw[0].gcd(raw[1])
    return raw,[v//g for v in raw],g

def half_anchors():
    I,G,Pi,q,op,flags=opposite_anchors()
    H,S,zD,zN,Dh,r0,r1,l0,l1,AR,AL,rg,lg=I
    qr=[sum(((-1)**j*comb(k,j)*q[k] for k in range(j,5)),zero0) for j in range(5)]
    regs=flags+op+[aa-2,bb-2,2*aa-1,1-2*bb,2*S-H,2*zN-zD]
    ev=lambda q,c:sum((x*c**i for i,x in enumerate(q)),zero0)
    def half_raw(q,w,l0,l1):
      U=8*l0*l1*ev(q,w/2);T=2*(l0*ev(q,w)+l1*q[0])
      A=w**3*l0*l1*(q[3]+3*w*q[4]/2)+U+(l0-l1)*T
      B=-2*w*l1*q[0]
      return (4*w*l0-2*(l0-l1))*B+A*(1-2*w)
    raw=[half_raw(q,aa,l0,l1),half_raw(qr,bb,r0,r1)]
    assert [v.degrees() for v in raw]==[(57,43),(53,44)]
    print('HALF raw',[(v.degrees()) for v in raw],flush=True)
    halves,traces=zip(*(strip(v,regs) for v in raw))
    assert [v.degrees() for v in halves]==[(32,25),(29,26)]
    print('HALF anchors',[(v.degrees(),T) for v,T in zip(halves,traces)],flush=True)
    LP,gL=raw_form(q,aa,l0,l1);RP,gR=raw_form(qr,bb,r0,r1)
    L,R=half_chord_line(q,aa),half_chord_line(qr,bb)
    for j,((raw,lin,g),orig) in enumerate(zip([L,R],[LP,RP])):
        co=raw[0]*orig[1]-raw[1]*orig[0]
        assert (co%halves[j]).is_zero()
        print('HALF chord',j,[v.degrees() for v in lin],g.degrees(),co.degrees(),flush=True)
    def cp(l,r):return l[0]*r[1]+l[1]*(r[0]+r[1])
    raw=[cp(L[1],RP),cp(LP,R[1])]
    C,t=zip(*(strip(v,regs) for v in raw))
    assert [v.degrees() for v in C]==[(80,68),(80,68)] and t==([],[])
    assert all(a.gcd(b).total_degree()==0 for a,b in zip(halves,C))
    print('HALF chord Π',[(v.degrees(),T,A.degrees()[0]*v.degrees()[1]+A.degrees()[1]*v.degrees()[0]) for v,T,A in zip(C,t,halves)],flush=True)
    return halves,C,I,G,q,regs

def reduced_weight_pair(K,a,b,Q,side):
    """No reciprocal, plateau Q, H_x, N_x, T_x, or affine-charge pivot."""
    X=K.gen();Y=1-X;d=1-b;ze=K([0])[0];un=K([1])[0]
    _,_,(s,z,rho,eta,D8,AL,AR,l0,l1,r0,r1,_,_,sm)=model(K,a,b)
    def inv(w,s0,s1,F):
      u,W,T,A,B=inv_shape(K,w,(s0,s1),F)
      assert B!=0
      tau=A/B
      P=w*(u+(X-w/2)*(T*tau-W))
      h=-2*((X-w/2)*(w*s0-(s0-s1)*X)+tau*X*(X-w)*(X-w/2))/(w*w*s0)
      return tau,P,h
    tL,P,hL=inv(a,l0,l1,Q)
    tR,PR0,hR0=inv(b,r0,r1,Q(Y))
    PR,hR=PR0(Y),hR0(Y)
    scale=P(z)/PR(z)
    assert scale!=0 and P==scale*PR
    XL=Q(0)-(Q(0)+l0*Q(a)/l1)*X/a
    XR=Q(1)-(Q(1)+r0*Q(d)/r1)*Y/b
    fL=X**2*(a-X)/a
    fR=Y**2*(X-d)/(b*scale)
    assert Q-P*fL==XL*hL and Q-P*fR==XR*hR
    h=un/2
    assert h!=a and h!=d and s!=h and z!=h
    if side=='left':
      assert a!=1 and a!=h and hL(h)==0
      assert tL==2*l0+l1/(a-h)
      assert hL==-2*(X-a/2)*(X-h)*(tL*X-2*a*l0)/(a*a*l0)
      assert 8*a*Q(h)==(2*a-1)*P(h)
      chord=8*a**3*Q(h)*(2*X-a)+8*(2*a-1)*Q(a/2)*(1-2*X)
      assert chord==a*a*(2*a-1)*(1-a)*P
    elif side=='right':
      assert b!=1 and b!=h and hR(h)==0
      assert tR==2*r0+r1/(b-h)
      assert hR==-2*(Y-b/2)*(Y-h)*(tR*Y-2*b*r0)/(b*b*r0)
      assert 8*b*Q(h)==(2*b-1)*PR(h)
      chord=8*b**3*Q(h)*(2*Y-b)+8*(2*b-1)*Q(1-b/2)*(1-2*Y)
      assert chord==b*b*(2*b-1)*(1-b)*PR
    else:
      assert False
    assert Q(h)!=0 and P(h)!=0
    E=XL*XR
    U=(E(z)/P(z)*(X-s)-E(s)/P(s)*(X-z))/(z-s)
    lam=E[2]-P[1]*U[1]
    assert E-P*U==lam*(X-s)*(X-z)
    detl=P[1]*XL[0]-P[0]*XL[1];detr=P[1]*XR[0]-P[0]*XR[1]
    assert lam*P(s)*P(z)==detl*detr
    Gam=sm*Q(z)/(a*b*scale*E(z))
    O=X*(X-1)*(X-a)*(X-d)
    def it(f):return sum((f[i]/(i+1) for i in range(f.degree()+1)),ze)
    assert rho*Q(s)==-it(O*Q) and rho==-O(s)/D8
    C0=Q*(fL+fR)-P*fL*fR+hL*hR*U
    res=[]
    for x,f in [(a,-a*a/2),(d,-b*b/(2*scale))]:
      g,r=divmod(O,X-x);assert r.is_zero()
      Vx=it(g*Q)-rho*Q(s)/(x-s)
      A=Q(x)-f*P(x);H=hL(x)*hR(x)*(x-s)*(x-z)
      m=f*Vx/(x*(x-1))
      N=Gam*P(x)*A+m*H;T=m*Q(x)*A
      old=(x-s)*x*(x-1)*(m*(C0(x)-f*Q(x))-Gam*lam*A)
      mark=lam*N-T
      assert P(x)*old==-(x-s)*x*(x-1)*mark
      res.append([old,mark,N,T,Q(x),A,H,Vx])
    det=res[0][2]*res[1][3]-res[1][2]*res[0][3]
    return res,[s,z,rho,eta,tL,tR,lam,Gam,det]

def half_inventory(i,A,C,folder):
    from ast import literal_eval
    import gzip,hashlib
    degrees=[4095,3974]
    u,v=map(ints,[A,C]);p0=1152921504606847009
    assert native_eval_interpolate(as_arrays(u),as_arrays(v),p0)==mpoly_result(u,v,p0)
    if folder is None:
        n=norm(A,C,['left','right'][i]+' calibrated carrier cubic',cap=460)
        assert n.degree()==degrees[i]
        fs=[(monic(P([int(x) for x in f.coeffs()])),m) for f,m in n.factor()[1]]
    else:
        ds=['b40ab92416b7ad3fbc1ff2f4d7be3dc9894bea72f2d576b23e0de3732e12bf3f',
            '988bd95526e1594aa037c254ebe93bcf8f8cc76d6795ccf8160ab1bd3cee91be']
        f=Path(folder)/['half-L.txt.gz','half-R.txt.gz'][i]
        digest=hashlib.sha256(f.read_bytes()).hexdigest()
        assert digest==ds[i]
        with gzip.open(f,'rt') as z:
            fs=[(P([F(x) for x in c]),m) for c,m in literal_eval(z.read())]
        assert all(f[f.degree()]==1 for f,_ in fs)
        print('reusing exact projection factor fixture',i,digest,flush=True)
    assert sum(f.degree()*m for f,m in fs)==degrees[i]
    ff={(f.degree(),m,f[f.degree()-1] if (f.degree(),m) in [(11,2),(12,2),(12,3),(1,9),(1,223),(1,168)] else 0):f
            for f,m in fs}
    keysL=[(1,223,0),(1,9,F(-1,2)),(8,168,0),(11,2,F(-1403,330)),(11,2,F(-71,14)),
           (12,3,F(-1442,275)),(12,3,F(-1244,275)),(12,12,0),(15,3,0),(57,10,0),(1644,1,0)]
    keysR=[(1,168,0),(2,1,0),(3,1,0),(4,2,0),(8,168,0),(9,1,0),(11,1,0),(11,4,0),
           (12,2,F(-1442,275)),(12,2,F(-1244,275)),(12,10,0),(15,1,0),(15,2,0),
           (18,1,0),(36,1,0),(57,10,0),(1548,1,0)]
    assert len(ff)==len(fs) and set(ff)==set([keysL,keysR][i])
    assert ff[(1,223 if i==0 else 168,0)]==P([0,1])
    if i==0:assert ff[(1,9,F(-1,2))]==P([F(-1,2),1])
    print('complete exact calibrated-half inventory',['left','right'][i],sorted(ff),flush=True)
    return ff

def double_half(i,f,A,C,r0):
    # Exact same-root transfer for the doubled field. Both A and A_b
    # share the simple forbidden r0 root; the exact double A root then
    # fills its disk by the nonzero second derivative modulo an odd p.
    Ds=[25,26][i]
    expectedNorm=[[474,470],[468,464]][i]
    for j,u in enumerate([A,A.derivative('b')]):
      t=norm_as_rational(u,r0,'carrier half doubled r0 '+str((i,j)))
      assert t.degree()==expectedNorm[j] and (t%f).is_zero()
    p,a0,b0=17,6,4
    K,a,b,red,ev,sp=residue(p,a0,b0)
    u,v,e=map(sp,(A,C,r0))
    assert [u.degree(),v.degree(),e.degree(),u.derivative().degree()]==[Ds,68,6,Ds-1]
    g=K([-b,1])
    assert u.gcd(v)==g*g and u.gcd(e)==g and u.derivative().gcd(e)==g
    d=(good_A(f,p,a0),int(e.derivative()(b)),int(u.derivative()(b)),int(u.derivative().derivative()(b)))
    assert d==(16,11,0,[6,15][i])
    print('whole doubled forbidden r0',i,(p,a0,b0),'full b degrees',(Ds,68,6,Ds-1),
          'F prime r0 prime A prime A second',d,'aux exact degrees',expectedNorm,flush=True)

def half_regular(i,f,A,C,q,regs):
    w=[
      ((83,6,12),(80,20),[78,73,37,19,5],
       [[11,20,8,73,65,12,42,55],[73,75,73,37,42,67,79,22]],
       [39,77,73,21,67,75,22,78,30]),
      ((41,19,20),(15,27),[35,27,34,10,16],
       [[10,36,28,29,26,21,2,22],[39,23,22,31,31,2,15,28]],
       [32,30,40,27,1,40,36,20,25])]
    (p,a0,b0),(da,db),qs,rs,es=w[i]
    K,a,b,red,ev,sp=whole(f,A,C,p,a0,b0,da,db)
    assert sp(C).degree()==68 and all(ev(g)!=0 for g in regs)
    Q=K([ev(g) for g in q])
    assert list(map(int,Q.coeffs()))==qs
    r,e=reduced_weight_pair(K,a,b,Q,['left','right'][i])
    assert [list(map(int,v)) for v in r]==rs and list(map(int,e))==es
    assert all(v[1]!=0 for v in r) and e[-1]!=0
    print('complete regular half-clock field',i,f.degree(),(p,a0,b0),(da,db),
        'b degrees', [25,26][i],68,'Q',qs,'ordinary rows',rs,'actual clocks, mass, eta, scales and determinant',es,flush=True)

def finish_half(i,A,C,I,G,q,regs,folder):
    H,S,zD,zN,Dh,r0,r1,l0,l1,*_=I
    ff=half_inventory(i,A,C,folder)
    if i==0:
        rows=[
          ((11,2,F(-1403,330)),bb,[1],(17,10,4),[25,68],[24,68]),
          ((11,2,F(-71,14)),None,[],(41,36,32),[24,66],[24,66]),
          ((12,3,F(-1442,275)),S,[1],(29,19,6),[25,68],[24,68]),
          ((12,3,F(-1244,275)),G[4],[1],(37,7,30),[25,68],[24,68]),
          ((15,3,0),S-aa*H,[1],(37,8,8),[25,68],[24,68]),
          ((12,12,0),zD,[1,1],(23,20,20),[25,68],[23,66]),
          ((8,168,0),H,[1]*8,(19,13,4),[25,68],[17,68])]
    else:
        rows=[
          ((2,1,0),bb,[1],(19,7,2),[26,68],[25,68]),
          ((3,1,0),bb,[1],(23,14,20),[26,68],[25,68]),
          ((9,1,0),bb,[1],(17,11,3),[26,68],[25,68]),
          ((11,1,0),2*bb-1,[1],(47,3,3),[26,68],[25,67]),
          ((15,1,0),bb,[1],(31,20,19),[26,68],[25,68]),
          ((4,2,0),None,[],(23,4,18),[25,66],[25,66]),
          ((12,2,F(-1442,275)),S,[1],(29,19,6),[26,68],[25,68]),
          ((12,2,F(-1244,275)),G[4],[1],(37,7,30),[26,68],[25,68]),
          ((15,2,0),S-aa*H,[1],(23,18,21),[26,68],[25,68]),
          ((11,4,0),None,[],(41,36,32),[25,65],[25,65]),
          ((12,10,0),zD,[1,1],(23,8,20),[26,68],[24,68]),
          ((8,168,0),H,[1]*8,(17,8,16),[26,68],[18,67])]
    for key,g,sat,p,ex,md in rows:exact_small(ff[key],A,C,g,sat,p,ex,md)
    if i==1:
        for m,E,D,(p,a0,b0,da,db) in [
              (18,l0,529,(59,54,38,16,39)),(36,l1,613,(17,16,3,8,1))]:
            f=ff[m,1,0]
            n=norm_as_rational(A,E,'carrier half right auxiliary '+str(m))
            assert n.degree()==D and (n%f).is_zero()
            K,a,b,red,ev,sp=whole(f,A,C,p,a0,b0,da,db)
            u,v,e=map(sp,(A,C,E))
            assert [v.degree() for v in [u,v,e]]==[26,68,9]
            assert u.gcd(e)==K([-b,1])==u.gcd(v)
            print('whole right exact auxiliary slope',m,D,(p,a0,b0),(da,db),(26,68,9),flush=True)
    double_half(i,ff[57,10,0],A,C,r0)
    half_regular(i,ff[[1644,1548][i],1,0],A,C,q,regs)

def main():
    import argparse,sys
    sys.set_int_max_str_digits(100000)
    a=argparse.ArgumentParser()
    a.add_argument('--side',choices=['left','right','both'],default='both')
    a.add_argument('--fixtures',help='optional earlier exact projection outputs checked by SHA256')
    o=a.parse_args()
    start=monotonic()
    As,Cs,I,G,q,regs=half_anchors()
    for i in [0,1]:
        if o.side in ['both',['left','right'][i]]:
            finish_half(i,As[i],Cs[i],I,G,q,regs,o.fixtures)
    print('calibrated carrier clock exits',o.side,'seconds %.3f'%(monotonic()-start),flush=True)
if __name__=='__main__':main()
