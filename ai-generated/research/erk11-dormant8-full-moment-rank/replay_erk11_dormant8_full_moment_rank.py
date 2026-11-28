#!/usr/bin/env python3
"""Full corrected moment rank, dormant 8 / active 9. Requires python-flint 0.9.0."""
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

def main():
    pol,flags,F60=project()
    assert [q.degrees() for q in pol]==[(4,4),(12,8),(8,12)]
    assert F60.degree()==60 and [(f.degree(),k) for f,k in F60.factor()[1]]==[(60,1)]
    assert dv(pol[0].resultant(pol[1],'b')).degree()==dv(pol[0].resultant(pol[2],'b')).degree()==80
    C,a,b,red,ev,spec=residue(31,7,19)
    assert good_A(F60,31,7)==1
    rows=list(map(spec,pol))
    assert [r.degree() for r in rows]==[4,8,12]
    assert rows[0].derivative()(b)==27 and rows[0].gcd(rows[1]).gcd(rows[2])==C([12,1])
    assert [int(ev(q)) for q in flags]==[7,19,25,18,22,7,10,8,10,6,22,19,8]
    print('full Jacobi width ingress p=31 a=7 b=19; derivatives 1,27, whole gcd b-19',flush=True)
    M,ALT,data=model(C,a,b)
    assert len(rref(M)[0])==2
    assert list(map(int,[data[0],data[1],data[3],data[4],data[2]]))==[28,23,19,10,25]
    Q=cof(C,M[:2]+ALT[:2])
    assert list(map(int,Q.coeffs()))==[13,4,21,0,26]
    assert Q(0)==13 and Q(1)==2
    l0,l1,r0,r1=data[7:11]
    assert list(map(int,[l0,l1,r0,r1]))==[19,12,8,8]
    tL,PL=interpret(C,a,inv_shape(C,a,(l0,l1),Q))
    tR,PR=interpret(C,b,inv_shape(C,b,(r0,r1),Q(1-C.gen())))
    assert int(tL)==11 and int(tR)==27
    assert list(map(int,PL.coeffs()))==[20,19] and list(map(int,PR.coeffs()))==[27,5]
    m=PL[0]*PR[1]+PL[1]*(PR[0]+PR[1])
    assert m==26
    print('both same-clock rows repair rank; shape',list(map(int,Q.coeffs())),
         'two products',11,27,'P lines',[20,19],[27,5],'nonzero projectivity',int(m),flush=True)
if __name__=='__main__':
    main()
