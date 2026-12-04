
#!/usr/bin/env python3
"""Exact rank-two F5 forward/scalar core with the prescribed quadratic cofactor shape.
This is only a low-order construction. mpmath intervals and exact SymPy factor checks."""
from fractions import Fraction
from functools import lru_cache
from math import prod
import mpmath as mp
import sympy as sy
mp.iv.dps=120
I=mp.iv
def Q0(z):
    r=Fraction(z);return I.mpf(r.numerator)/r.denominator
def box(a,b):return I.mpf([Q0(a).a,Q0(b).b])
def nv(v):return 0 not in I.mpf(v)
def chk(v):return 0 in I.mpf(v) and I.mpf(v).delta<Q0("1e-27")
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def pcoef(xs):
    q=[Q0(1)]
    for t in xs:
       w=[Q0(0)]*(len(q)+1)
       for j,a in enumerate(q):w[j]-=a*t;w[j+1]+=a
       q=w
    return q
def pv(pol,t):
    w=0
    for u in reversed(pol):w=w*t+u
    return w
def int01(pol):return sum(w/(j+1)for j,w in enumerate(pol))
def nodescore(nodes,mom):
    return [dot(pcoef(nodes[:i]+nodes[i+1:]),mom)/prod(t-u for j,u in enumerate(nodes)if j!=i)for i,t in enumerate(nodes)]
def solve(A,b):
    M=[list(row)+[v]for row,v in zip(A,b)]
    for i in range(len(M)):
       j=max(range(i,len(M)),key=lambda j:abs(float(I.mpf(M[j][i]).mid)))
       M[i],M[j]=M[j],M[i]
       assert nv(M[i][i])
       z=M[i][i];M[i]=[v/z for v in M[i]]
       for j in range(i+1,len(M)):
          z=M[j][i];M[j]=[x-z*y for x,y in zip(M[j],M[i])]
    y=[Q0(0)]*len(M)
    for i in range(len(M)-1,-1,-1):y[i]=M[i][-1]-dot(M[i][i+1:-1],y[i+1:])
    return y
def bisect(f,r0,r1,n=220):
    r0,r1=Fraction(r0),Fraction(r1)
    f0=f(Q0(r0));f1=f(Q0(r1))
    assert nv(f0) and nv(f1) and float(f0.mid)*float(f1.mid)<0
    sign=f0>0
    for k in range(n):
       m=(r0+r1)/2;fm=f(Q0(m))
       if not nv(fm):break
       if (fm>0)==sign:r0=m
       else:r1=m
    return box(r0,r1)

pc=[-1,21,-140,420,-630,462,-132]
kc=[-1,20,-120,300,-330,132]
k=lambda t:pv(kc,t)
p=lambda t:pv(pc,t)
K=lambda t:t*(t-1)
Q=lambda t:K(t)**2
dQ=lambda t:2*K(t)*(2*t-1)

import mpmath as mp
from fractions import Fraction
mp.mp.dps=160;mp.iv.dps=220
def cf(C,x):
 q=Fraction(x);return C.mpf(q.numerator)/q.denominator
def eps_pol(C,x,y):
 g1=1170*x**3*y-90*x**3-975*x*x*y*y-876*x*x*y+87*x*x+717*x*y*y+20*x*y-17*x-50*y*y+14*y
 g2=-41184*x**3*y**3+81495*x**3*y*y-63702*x**3*y+23031*x**3+80532*x*x*y**3-153207*x*x*y*y+115110*x*x*y-41787*x*x-43500*x*y**3+78114*x*y*y-55916*x*y+20998*x+4128*y**3-6384*y*y+4512*y-2240
 return [g1,g2]
def jac(C,x,y):
 return C.matrix([
 [3510*x*x*y-270*x*x-1950*x*y*y-1752*x*y+174*x+717*y*y+20*y-17,1170*x**3-1950*x*x*y-876*x*x+1434*x*y+20*x-100*y+14],
 [-123552*x*x*y**3+244485*x*x*y*y-191106*x*x*y+69093*x*x+161064*x*y**3-306414*x*y*y+230220*x*y-83574*x-43500*y**3+78114*y*y-55916*y+20998,
  -123552*x**3*y*y+162990*x**3*y-63702*x**3+241596*x*x*y*y-306414*x*x*y+115110*x*x-130500*x*y*y+156228*x*y-55916*x+12384*y*y-12768*y+4512]])
root=mp.findroot(lambda x,y:eps_pol(mp.mp,x,y),(mp.mpf('.69238'),mp.mpf('-.19463')),J=lambda x,y:jac(mp.mp,x,y),tol=mp.mpf('1e-141'))
cc=[mp.nstr(v,135)for v in root]
J0=jac(mp.mp,*root)**-1
JJ=[[mp.nstr(v,135)for v in row]for row in J0.tolist()]
C=mp.iv
rad=cf(C,"1e-80")
X=[C.mpf([(cf(C,u)-rad).a,(cf(C,u)+rad).b])for u in cc]
F=C.matrix(eps_pol(C,*[cf(C,u)for u in cc]));J=C.matrix([[cf(C,u)for u in row]for row in JJ])
assert max(abs(u)for u in J*F)<rad/100
assert max(sum(abs(u)for u in row)for row in (C.eye(2)-J*jac(C,*X)).tolist())<cf(C,"1e-55")
print('Guarded early x,y real root',*[mp.nstr(v,22)for v in root],flush=True)


b=Q0("1/5");x,y=X
c0=Q(b)
w=(b-x)*Q(x)/Q(b)
c1=Q(x)+dQ(b)*w
JK=lambda z:-z**3/3+z*z/2-Q0("1/6")
r0=-JK(b)/c0;r1=(w*K(b)-JK(x))/c1
ap=(r0-r1)*b*x/(x-b);be=r0-ap/b
eta=(5*(b+x)-3)/4;mu=(5*(b+x)-3)/2-5*b*x
den=b-eta-mu*(be+ap/y)
assert nv(den)
c2=((y-eta)*Q(y)+mu*JK(y))/den
ccs=[c0,c1,c2];ts=[b,x,y]
assert all(map(nv,ccs))
q0=6*ap
q1,q2=solve([[b,b*b],[x,x*x]],[K(b)*k(b)/c0-q0,K(x)*k(x)/c1-q0])
assert chk((q0+y*(q1+y*q2))*c2-K(y)*k(y))
q3=prod(-t for t in ts)
def moment(g):
    signed=lambda u:sum(c*(1-u**(j+1))/(j+1)for j,c in enumerate(g))
    return sum(signed(t)/(c*prod(t-w for l,w in enumerate(ts)if j!=l))
         for j,(t,c) in enumerate(zip(ts,ccs)))+6*ap*signed(Q0(0))/q3
test=pcoef([Q0(1),b,x,Q0(0),Q0(0)])
assert chk(moment(test))
def fitted(e):
    l=solve([[1,t,t*t]for t in [Q0(0),b,x]],
       [-Q0(1)]+[6*c*(be+ap/t-e/2)/(t-1)for t,c in zip(ts[:2],ccs[:2])])
    return [-l[0],l[0]-l[1],l[1]-l[2],l[2]]
v0=moment(fitted(Q0(0)));v1=moment(fitted(Q0(1)))
assert nv(v1-v0)
e=-v0/(v1-v0)
assert nv(e) and chk(moment(fitted(e)))
a=(1+1/e)/2
assert all(nv(a-t)for t in [Q0(0),Q0(1),b,x,y])
assert a>Q0(".44173") and a<Q0(".44174")
alpha=-ap*dQ(a);beta=K(a)-be*dQ(a)
alphaW=(a-b)*dQ(a)+Q(a)
rc=[-dQ(a)*q for q in [q0,q1,q2]]
R=lambda t:pv(rc,t)
eps=Q0("1e-15")
f=lambda t:eps*R(t)**2
dTQ=lambda t:t*dQ(t)+Q(t)
J=JK
s33=I.sqrt(33);s15=I.sqrt(15)
s0=Q0("1/2")
s1=s33*I.sqrt(15+2*s15)/66;s2=s33*I.sqrt(15-2*s15)/66
sig=[s0-s1,s0-s2,s0,s0+s2,s0+s1]
lob=[Q0(0),*sig,Q0(1)]
lw=nodescore(lob,[Q0(Fraction(1,j+1))for j in range(7)])
assert chk(lw[0]-Q0("1/42")) and chk(lw[-1]-Q0("1/42"))
for power in range(12):assert chk(dot(lw,[t**power for t in lob])-Q0(Fraction(1,power+1)))
B3=lambda u:(u-b)*(u-x)*(u-y)
R3=lambda u:(u-Q0(".18"))*(u-Q0(".42"))*(u-Q0(".72"))
dk=lambda u:pv([j*w for j,w in enumerate(kc) if j],u)
# P11=B3*(k*R3/132+epsilon*S4), where each target node prescribes P11,
# and the quartic with a simple endpoint root determines the signed Jacobi numerator.
S4vals=[f(t)/(eps*m*(t-1)*dk(t)*B3(t))for t,m in zip(sig,lw[1:-1])]
def S4(u):return sum(w*prod((u-t)/(s-t)for j,t in enumerate(sig)if j!=i) for i,(w,s)in enumerate(zip(S4vals,sig)))
def poly(u):return k(u)*R3(u)/132+eps*S4(u)
brackets=[(".08487",".08491"),(".17997",".18003"),(".26554",".26562"),(".41997",".42005"),
          (".49997",".50003"),(".71997",".72003"),(".73438",".73448"),(".91507",".91516")]
later=[bisect(poly,l,r,220)for l,r in brackets]
T=[b,x,y,*later]
assert all(nv(t-u)for i,t in enumerate(T)for u in T[:i])
assert all(nv(t)and nv(t-1)and nv(R(t))and nv(k(t))for t in T)
labels=[Q0(0),Q0(1),*T]
mom=[dot(lw,[t**j for t in lob])for j in range(13)]
mom[-1]-=eps*rc[-1]**2/132
W=nodescore(labels,mom)
assert all(nv(w)for w in W)
assert chk(W[0]-Q0("1/42"))
assert chk(mom[-1]-Q0("1/13")-Q0("1/9513504")+eps*rc[-1]**2/132)
Pprime=[prod(t-u for j,u in enumerate(T)if j!=i)for i,t in enumerate(T)]
assert all(chk(w*p(t)*r-f(t))for w,t,r in zip(W[2:],T,Pprime))
# In exact arithmetic this identity comes from interpolation at the five
# Jacobi sites: multiply by T and compare the two degree-four polynomials.
L0=-Q(b)/dQ(a)
L=[K(t)*k(t)/R(t)for t in T]
U=[(beta+alpha/t)*l for t,l in zip(T,L)]
V=[u-beta*l for u,l in zip(U,L)]
assert chk(L[0]-L0) and nv(L[0])
assert chk(R(Q0(0))-6*alpha)
for j in range(7):
  assert chk(sum(w*t**j*l for w,t,l in zip(W[2:],T,L)))
  assert chk(sum(w*t**j*u for w,t,u in zip(W[2:],T,U)))
for j in range(8):assert chk(sum(w*t**j*v for w,t,v in zip(W[2:],T,V)))
for j in range(4):assert chk(sum(w*t**j*v*v for w,t,v in zip(W[2:],T,V)))
for j in range(2):
  for X,Y0 in [(L,L),(L,U),(U,U)]:
    assert chk(sum(w*t**j*l*u for w,t,l,u in zip(W[2:],T,X,Y0)))


# Exact symbolic check: the resultants used above are the actual rational gates.
bs=sy.Rational(1,5);xs,ys,it=sy.symbols("x y T")
ks=lambda t:t*(t-1);qs=lambda t:ks(t)**2
dqs=lambda t:2*ks(t)*(2*t-1)
js=lambda t:-t**3/3+t*t/2-sy.Rational(1,6)
ks5=lambda t:sum(c*t**j for j,c in enumerate(kc))
cb=qs(bs)
ws=(bs-xs)*qs(xs)/qs(bs)
cx=qs(xs)+dqs(bs)*ws
rb=-js(bs)/cb;rx=(ws*ks(bs)-js(xs))/cx
ape=(rb-rx)*bs*xs/(xs-bs);bee=rb-ape/bs
ax=(5*(bs+xs)-3)/4;bx=(5*(bs+xs)-3)/2-5*bs*xs
cy=((ys-ax)*qs(ys)+bx*js(ys))/(bs-ax-bx*(bee+ape/ys))
tt=[bs,xs,ys];cs=[cb,cx,cy]
pprime=[sy.prod(t-u for j,u in enumerate(tt)if j!=i)for i,t in enumerate(tt)]
cp=-bs*xs*ys
imp=sy.integrate((it-1)*(it-bs)*(it-xs)*it**2,it)
sig=lambda v:imp.subs(it,1)-imp.subs(it,v)
ff1=sum(sig(t)/(c*p1)for t,c,p1 in zip(tt,cs,pprime))+6*ape*sig(0)/cp
ff2=sum(ks(t)*ks5(t)/(c*t*p1)for t,c,p1 in zip(tt,cs,pprime))+6*ape/cp
for got,expected in zip((ff1,ff2),eps_pol(None,xs,ys)):
    quotient=sy.cancel(got/expected)
    assert sy.degree(quotient.as_numer_denom()[0],xs)<=0 and sy.degree(quotient.as_numer_denom()[0],ys)<=0
    assert quotient!=0
N=13
rawT=[a,*T,Q0(0)]
Le=[Q0(0),*L,Q0(0)];Ue=[Q0(0),*U,Q0(0)]
B=[[Q0(0)]*N for _ in range(N)]
hs=[dQ,dTQ,K]
for i in range(1,N):
    t=rawT[i];B[i][0]=Le[i]
    inds=list(range(1,min(i,4)))
    target=[-Q(t),-t*Q(t)+alphaW*Le[i],J(t)+Ue[i]]
    if inds:
       es=solve([[h(rawT[k])for k in inds]for h in hs[:len(inds)]],
              [g-Le[i]*h(a)for g,h in zip(target,hs)])
       for k,g in zip(inds,es):B[i][k]=g
    for g,h in zip(target,hs):assert chk(dot(B[i],[h(u)for u in rawT])-g),(i,h,g)

assert B[-1][0]==0
# All five first-three transfer tests are exact consequences of the two
# polynomial gates and the fixed affine solve. Keep this direct interval replay.
for j in range(5):
   p=pcoef([Q0(1)]+[Q0(0)]*j)
   jp=lambda t:sum(w*(1-t**(k+1))/(k+1)for k,w in enumerate(p))
   z=[Q0(0)]+[pv(p,t)-6*p[0]*u for t,u in zip(T,U)]+[Q0(0)]
   dd=[(dot(B[i],z)-jp(t)+6*jp(Q0(0))*U[i-1])/L[i-1]for i,t in enumerate(T[:3],1)]
   slope=(dd[1]-dd[0])/(x-b)
   assert chk(dd[2]-(dd[0]+slope*(y-b)))
print('All five prescribed augmented-polynomial early transfer tests passed.',flush=True)
# The mirror is not dropped. A deliberately simple nonzero low-annihilating
# covector is used only for these raw low checks, not claimed to pay high adjoints.
nu=[Q0(0)]+[1/((t-1)*d*1000000)for t,d in zip(T,Pprime)]+[Q0(0)]
assert any(nv(v)for v in nu)
wt=-a/W[0]
assert chk(wt+42*a) and nv(wt)
A=[[Q0(0)]*19 for _ in range(19)]
A[1][0]=A[2][1]=Q0("1/2");A[3][2]=Q0(1)
A[4][:4]=list(map(Q0,['1/6','1/3','1/3','1/6']))
D0=[[1,0,0,0,0],[-3,2,2,1,-2],[2,-2,-2,-1,3]]
DD=[[sum(D0[k][j]*(1-t)**k for k in range(3))for j in range(5)]for t in rawT]
II=[[sum(D0[k][j]*(1-t)**(k+1)/(k+1)for k in range(3))for j in range(5)]for t in rawT]
ids=list(range(5,17))+[18]
for i in range(N):
    row=A[ids[i]]
    for j in range(5):row[j]=II[i][j]-sum(B[i][k]*DD[k][j]for k in range(i))
    for j in range(i):row[ids[j]]=B[i][j]
for j in range(5):A[17][j]=II[0][j]+sum(nu[k]*DD[k][j]for k in range(N))
for j in range(N-1):A[17][ids[j]]=-nu[j]
A[18][17]=wt;A[18][5]-=wt
sc=[W[1],Q0(0),Q0(0),Q0(0),Q0(0),Q0(1),*W[2:],Q0(-1),W[0]]
cl=[sum(row)for row in A]
@lru_cache(None)
def size(t):return 1+sum(map(size,t))
@lru_cache(None)
def tree(n):
    if n==1:return [()]
    V=[t for j in range(1,n)for t in tree(j)]
    def walk(i,r):
       if r==0:yield ()
       for j in range(i,len(V)):
          t=V[j];k=size(t)
          if k>r:break
          for u in walk(j,r-k):yield (t,)+u
    return list(walk(0,n-1))
@lru_cache(None)
def raw(t):
    v=[Q0(1)]*19
    for u in t:v=[x*size(u)*dot(row,raw(u))for x,row in zip(v,A)]
    return v
# All low physical primitive shapes are checked directly in the original recursion.
for n in range(1,6):
    for t in tree(n):
       e=[dot(A[i],raw(t))-cl[i]**n/n for i in ids]
       assert chk(e[-1])
       if n<=4:assert all(chk(z)for z in e[1:])
       else:
          pars=solve([[Le[i],Ue[i]]for i in [1,2]],[e[i]for i in [1,2]])
          assert all(chk(ee-pars[0]*l-pars[1]*u)for ee,l,u in zip(e[1:],Le[1:],Ue[1:]))
got=0
for n in range(1,7):
    for t in tree(n):
       assert chk(dot(sc,raw(t))-Q0(Fraction(1,n))),(n,t)
       got+=1
print("Genuine rank-two low core; quadratic cofactor shape, λ_w=1/42, L_w=U_w=0, live mirror tap.")
print("Literal early b,x,y:",*[float(v.mid)for v in [b,x,y]])
assert got==37
print("All",got,"original weights through six also replay; no claim on high adjoints.")
