
#!/usr/bin/env python3
"""Exact real Lobatto-fed scalar and forward core of the exterior rank-one F5 layout.
Not an order-twelve tableau. Uses mpmath interval arithmetic and SymPy exact early identities."""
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
a,b,x,zeta=map(Q0,["6/25","1/5","-1/12","20381/105220"])
eps=Q0("-1e-7");omega=Q0("1/3")
f=lambda t:eps*(t-zeta)**2*(t-omega)
Y=[-824323,1921518,-2688883,1600528]
y=bisect(lambda u:pv(Y,u),".9933",".9934",250)
s33=I.sqrt(33);s15=I.sqrt(15)
s0=Q0("1/2")
s1=s33*I.sqrt(15+2*s15)/66;s2=s33*I.sqrt(15-2*s15)/66
sig=[s0-s1,s0-s2,s0,s0+s2,s0+s1]
lob=[Q0(0),*sig,Q0(1)]
lw=nodescore(lob,[Q0(Fraction(1,j+1))for j in range(7)])
assert chk(lw[0]-Q0("1/42")) and chk(lw[-1]-Q0("1/42"))
for power in range(12):assert chk(dot(lw,[t**power for t in lob])-Q0(Fraction(1,power+1)))
B3=lambda u:(u-b)*(u-x)*(u-y)
R3=lambda u:(u-Q0(".36"))*(u-Q0(".63"))*(u-Q0(".86"))
dk=lambda u:pv([j*w for j,w in enumerate(kc) if j],u)
# P11=B3*(k*R3/132+epsilon*S4), where each target node prescribes P11,
# and the cubic double-root f determines the signed Jacobi numerator.
S4vals=[f(t)/(eps*m*(t-1)*dk(t)*B3(t))for t,m in zip(sig,lw[1:-1])]
def S4(u):return sum(w*prod((u-t)/(s-t)for j,t in enumerate(sig)if j!=i) for i,(w,s)in enumerate(zip(S4vals,sig)))
def poly(u):return k(u)*R3(u)/132+eps*S4(u)
brackets=[(".0848",".08495"),(".26559",".26565"),(".354",".356"),(".501",".503"),
          (".660",".664"),(".707",".710"),(".838",".842"),(".931",".934")]
later=[bisect(poly,l,r,220)for l,r in brackets]
T=[b,x,y,*later]
assert all(nv(t-u)for i,t in enumerate(T)for u in T[:i])
assert all(nv(t)and nv(t-1)and nv(t-zeta)and nv(t-omega)and nv(k(t))for t in T)
labels=[Q0(0),Q0(1),*T]
mom=[dot(lw,[t**j for t in lob])for j in range(13)]
W=nodescore(labels,mom)
assert all(nv(w)for w in W)
assert chk(W[0]-Q0("1/42")) and chk(mom[-1]-Q0("1/13")-Q0("1/9513504"))
Pprime=[prod(t-u for j,u in enumerate(T)if j!=i)for i,t in enumerate(T)]
assert all(chk(w*p(t)*r-f(t))for w,t,r in zip(W[2:],T,Pprime))
# In exact arithmetic this identity comes from interpolation at the five
# Jacobi sites: multiply by T and compare the two degree-four polynomials.
L0=-Q(b)/dQ(a)
amp=L0*(b-zeta)/p(b)
L=[amp*p(t)/(t-zeta)for t in T]
assert chk(L[0]-L0) and nv(L[0])
for j in range(7):assert chk(sum(w*t**j*l for w,t,l in zip(W[2:],T,L)))
assert all(chk(sum(w*t**j*l*l for w,t,l in zip(W[2:],T,L)))for j in range(2))

def h(t,j):return K(t)*t**j
def J(t,j):return (1-t**(j+3))/(j+3)-(1-t**(j+2))/(j+2)
# Exact rational proof of the forced first two clocks and cubic of the third.
u=sy.symbols('u');r=sy.Rational;bs=r(1,5);xs=-r(1,12);zs=r(20381,105220)
ps=sy.Poly.from_list(list(reversed(pc)),u).as_expr()
Ks=lambda u:u*(u-1)
Hs=[Ks(u)*u**j for j in range(3)]
Jsy=lambda f,t:sy.integrate(f,(u,t,1))
R2=(xs*(xs-1))**2/(bs*(bs-1))**2*(1-(xs-bs)*2*(2*bs-1)/(bs*(bs-1)))
assert sy.factor(R2*(xs-zs)*ps.subs(u,bs)-(bs-zs)*ps.subs(u,xs))==0
M=sy.Matrix([[Jsy(hh,bs),hh.subs(u,bs),hh.subs(u,xs)]for hh in Hs])
R3y=(M.inv()*sy.Matrix([Jsy(hh,u)for hh in Hs]))[0]
polyY=sy.Poly.from_list(list(reversed(Y)),u).as_expr()
assert sy.factor(R3y*(u-zs)*ps.subs(u,bs)-(bs-zs)*ps
                 -3*(u-1)*(5*u-1)*(12*u+1)*polyY/r(218857600))==0

N=13
rawT=[a,*T,Q0(0)]
Le=[Q0(0),*L,Q0(0)]
B=[[Q0(0)]*N for _ in range(N)]
for i in range(1,N):
    t=rawT[i];B[i][0]=Le[i]
    inds=list(range(1,min(i,4)))
    if inds:
       es=solve([[h(rawT[k],j)for k in inds]for j in range(len(inds))],
              [J(t,j)-(Le[i]/L0)*J(b,j)for j in range(len(inds))])
       for k,g in zip(inds,es):B[i][k]=g
    for j in range(3):
       rr=dot(B[i],[h(u,j)for u in rawT])-J(t,j)-(h(a,j)-J(b,j)/L0)*Le[i]
       assert chk(rr),(i,j,rr)
assert B[-1][0]==0
# The mirror is not dropped. A deliberately simple nonzero low-annihilating
# covector is used only for these raw low checks, not claimed to pay high adjoints.
nu=[Q0(0)]+[t*(t-zeta)/(K(t)*d*1000000)for t,d in zip(T,Pprime)]+[Q0(0)]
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
       else:assert all(chk(ee*Le[1]-e[1]*ll)for ee,ll in zip(e[1:],Le[1:]))
got=0
for n in range(1,7):
    for t in tree(n):
       assert chk(dot(sc,raw(t))-Q0(Fraction(1,n))),(n,t)
       got+=1
print("Real 13-label Lobatto-moment scalar core: live terminal",W[0],"with base L_w = 0 and nonzero mirror tap.")
print("Literal early b,x,y, and intended common-cofactor ζ:",*[float(v.mid)for v in [b,x,y,zeta]])
print("All",got,"original weights through six also replay; no claim on high adjoints.")
