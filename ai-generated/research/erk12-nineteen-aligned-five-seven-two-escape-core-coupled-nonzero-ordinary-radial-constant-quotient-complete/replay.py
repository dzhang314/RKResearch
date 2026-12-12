#!/usr/bin/env python3
# Exact characteristic-zero proof and degree/guard transfer in README.
from flint import fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx
from itertools import permutations
from collections import Counter
from sympy import symbols, Poly, QQ
w0s=symbols('s'); d0=132*w0s**5-330*w0s**4+300*w0s**3-120*w0s**2+20*w0s-1
qt=Poly(d0.subs(w0s,2*w0s)+4*d0,w0s,domain=QQ)
assert qt.gcd(Poly(d0.subs(w0s,-3*w0s)-621*d0,w0s,domain=QQ)).degree()==0
print('Constant M/X: exact scale exclusion for a literal sixth/seventh pair.')
p=18433; C=fmpz_mod_poly_ctx(p); X0=C.gen(); D5=C([-1,20,-120,300,-330,132])
TT=C([-5,120,-960,3600,-6600,4752]); ts=sorted(int(x)for x,m in TT.roots())
assert ts==[1542,12668,16990,17465,17900]
F=fq_default_ctx(p,4,var='u'); Z=fq_default_poly_ctx(F); X=Z.gen(); zero=Z(0)
Zx=lambda a:Z(a)
def lift(pol):return Z([F(int(c)) for c in pol.coeffs()])
def f(x):return x*x*(2-x)
def wh(x):return x*x*(x-1)*(3*x-7)/3
def W(x,V):return (-x**3*(3*x*x-15*x+20)+(14-3*x*x-3*x)*V)/12
def bb(x,v):return [x,x*x,x**3,v,x**4+(x-1)*v/5]
def gg(x,v):return [(x*x-v)/2,(x**3-v)/3,(x**4+(x-2)*v)/4,(1-x)*v,(x**5+v*(x*x+x-3))/5]
dot=lambda a,b:sum((x*y for x,y in zip(a,b)),zero)
def old(S,L):
 a1=F(1);a2=F(2);n=F(-4)
 nodes=[(a1,a1),(a2,n),(a2,F(0)),(S,f(S)),(L,f(L))]
 ww=[F(0),F(0),-F(4)/3,wh(S),wh(L)]
 V=[bb(*r) for r in nodes]
 M=[[a[i] for a in V]+[F(i==j)for j in range(5)]for i in range(5)]
 for i in range(5):
  k=next(k for k in range(i,5)if M[k][i]!=0); M[i],M[k]=M[k],M[i]
  us=M[i][i]; M[i]=[a/us for a in M[i]]
  for k in range(5):
   if k!=i:M[k]=[a-M[k][i]*b for a,b in zip(M[k],M[i])]
 M=[r[5:]for r in M]
 fit=lambda L:[sum((L[i]*M[i][j]for i in range(5)),F(0))for j in range(5)]
 drv=fit([(a-1)*b for a,b in nodes])
 assert dot(drv,gg(X,X))==W(X,X) and dot(drv,gg(X,X**2))==W(X,X**2)
 Dt=lambda x,v:(x-1)*v-dot(drv,bb(x,v))
 L0=[F(-1),F(3),F(0)]
 tt=[lambda x,v:x**5,lambda x,v:x*x*v,W]
 ss=[lambda x:x**6/6,lambda x:0*x,lambda x:0*x]
 Fs=[fit([a**5 for a,b in nodes]),fit([a*a*b for a,b in nodes]),fit(ww)]
 nodes=[nodes[i] for i in (0,1,3,4)];ww=[ww[i] for i in (0,1,3,4)]
 def interp(xs,ys):
  y=zero
  for a,b in zip(xs,ys):
   z=Z(b)
   for u in xs:
    if u!=a:z=z*(X-u)/(a-u)
   y+=z
  return y
 a,b,c=(X for i in range(3))
 Gs=interp([a for a,v in nodes],[(a-2)*w/v for (a,v),w in zip(nodes,ww)])
 K0=(X-2)*W(X,F(0));K1=(X-2)*(W(X,F(1))-W(X,F(0)))-Gs
 AA=[]; BB=[]; EE=[]; FF=[]
 for i in range(3):
  fi=Fs[i]
  PL=interp([a for a,v in nodes],[(dot(fi,gg(a,v))[0]-ss[i](a)-L0[i]*w)/v for (a,v),w in zip(nodes,ww)])
  base=lambda v:dot(fi,gg(X,v))-ss[i](X)-L0[i]*W(X,v)-v*PL
  fbase=lambda v:tt[i](X,v)-dot(fi,bb(X,v))-L0[i]*Dt(X,v)
  A=base(F(0));B=base(F(1))-A;E=fbase(F(0));G=fbase(F(1))-E
  AA.append(A);BB.append(B);EE.append(E);FF.append(G)
 e=EE[0]+f(X)*FF[0]
 assert e==X*(X-1)*(X-2)*(X-S)*(X-L)
 assert EE[1]+f(X)*FF[1]==-e and EE[2]+f(X)*FF[2]==0
 assert EE[0](0)+EE[1](0)==0 and FF[0](0)+FF[1](0)==2
 return K0,K1,AA,BB,EE,FF

def det(rows):
 if len(rows)==1:return rows[0][0]
 return sum(((-1)**i*x*det([r[:i]+r[i+1:] for r in rows[1:]]) for i,x in enumerate(rows[0])),zero)
def lag(xs,ys):
 y=zero
 for a,b in zip(xs,ys):
  z=Z(b)
  for u in xs:
   if u!=a:z=z*(X-u)/(a-u)
  y+=z
 return y
from itertools import combinations
def squareco(S,R):
 xs=[F(1),F(2),S,R]
 return [lag(xs,[F(1),F(-4),f(S),f(R)]),
         lag(xs,[F(0),F(0),-wh(S)/f(S),-wh(R)/f(R)]),
         lag(xs,[F(0),F(0),-S*wh(S)/f(S),-R*wh(R)/f(R)])]
def recover(P,N,Den,S,R,r,marker):
 y,z=marker
 K0,K1,A,B,E,G=old(S,R)
 vy=N(y)/Den(y);vz=N(z)/Den(z)
 ky=K0(y)+vy*K1(y)
 assert ky!=0
 ell=[(a(y)+vy*b(y))/ky for a,b in zip(A,B)]
 def Dta(x,v):return 5*(x-2)*(v-f(x))/4
 dm=[Dta(y,vy),Dta(z,vz)]
 def extra(j,x,v,z):
  return E[j](x)+v*G[j](x)-(z-2)*ell[j]*Dta(x,v)
 for j in range(3):
  assert A[j](z)+vz*B[j](z)-ell[j]*(K0(z)+vz*K1(z))==0
 Rs=squareco(S,R)
 sy,sz=[v*v-v*Rs[0](x) for x,v in [(y,vy),(z,vz)]]
 M=[[v*Rs[1](x)+W(x,v), v*Rs[2](x)+x*W(x,v)] for x,v in [(y,vy),(z,vz)]]
 raw=M[0][0]*M[1][1]-M[0][1]*M[1][0];assert raw!=0
 q0=(sy*M[1][1]-sz*M[0][1])/raw
 q1=(M[0][0]*sz-M[1][0]*sy)/raw
 q=q0+q1*X; RF=Rs[0]+q0*Rs[1]+q1*Rs[2]
 k=-q(F(2))/3
 assert k not in (0,-4) and q0!=0
 for x,v in [(y,vy),(z,vz)]:
  assert v*v-v*RF(x)-q(x)*W(x,v)==0
 rows=[[A[j]-ell[j]*K0,B[j]-ell[j]*K1,extra(j,y,vy,X),extra(j,z,vz,X)]for j in range(3)]
 rows.append([-(X-2)*N,(X-2)*Den,Z(12*dm[0]),Z(12*dm[1])])
 mat=[r[1:]for r in rows]
 def rank3(xx):
  return any(det([[Z(v(xx))for v in row] for row in sel])!=0 for sel in combinations(mat,3))
 a2=F(2)
 assert any(u[2](a2)*v[3](a2)-u[3](a2)*v[2](a2)!=0 for u,v in combinations(rows,2))
 for xx in (F(1),S,R,y,z):assert rank3(xx)
 dc=det(rows)
 factors=(X-1)*(X-2)**2*(X-S)*(X-R)*(X-y)*(X-z)
 dr,rem=divmod(dc,factors);assert rem==0
 assert dr.degree()==2
 gg0=dr
 for sel in combinations(rows,3):
  d=det([u[1:]for u in sel])
  n=det([[-u[0],u[2],u[3]] for u in sel])
  # d can vanish on some residues; keep its zeros until another pivot eliminates them.
  eq=n*n+(q/3-RF)*n*d-q*P*d*d/3
  gg0=gg0.gcd(eq)
 assert gg0.degree()==0
count=Counter()
for t in ts:
 Praw=D5.compose(t*X0); assert Praw(1)!=0
 P=lift(Praw/Praw(1)); H,rem=divmod(P-X*X*(3*X*X-11*X+9),(X-1)*(X-2))
 assert rem==0 and H.degree()==3 and H.gcd(H.derivative()).degree()==0
 roots=[x for x,m in H.roots()]; assert len(roots)==3 and all(x not in (0,1,2,-3) for x in roots)
 N,rem=divmod(4*P+X**3*(3*X*X-15*X+20),X-2)
 assert rem==0 and N.degree()==4 and N(-3)!=0 and N(0)!=0
 Den=-3*(X+3)
 for S,R in permutations(roots,2):
  r=next(x for x in roots if x not in (S,R))
  # Same-clock eighth/ninth: three homogeneous coefficient tests, exact old factors.
  K0,K1,AA,BB,EE,GG=old(S,R)
  K=Den*K0+N*K1
  Fre=N-f(X)*Den; Delta=5*(X-2)*Fre/4
  cut=(X-1)**2*(X-2)**2*(X-S)**2*(X-R)**2*(X+3)
  Erows=[]
  for i in range(3):
   RN=Den*AA[i]+N*BB[i]
   B0=Den*EE[i]+N*GG[i]
   value=(X+3)*(K*B0-(X-2)*RN*Delta)+5*Fre*(BB[i]*K-RN*K1)
   deflated,rem=divmod(value,cut); assert rem==0 and deflated.degree()==5
   Erows.append(deflated)
  assert Erows[0].gcd(Erows[1]).gcd(Erows[2]).degree()==0
  count['same']+=1
  e=S+R;j=S*R;Q=(X-S)*(X-R)
  A,res=divmod(N-f(X)*Den,(X-1)*Q);assert res==0 and A.degree()==1 and A(r)==0
  Nsec=2*X*Den-(20-8*e+3*j)*A/2
  BB=(X-2)*(X-r)
  lin=Nsec%BB; alpha,beta=lin[1],lin[0]
  c1,c2=3*e-6,-3*j;c3=-6*j
  c4=beta*(2+r)+2*r*alpha
  dt=c1*beta-c2*alpha
  assert dt!=0
  pi=(c3*beta-c2*c4)/dt; ss=(c1*c4-c3*alpha)/dt
  rec=X*X-ss*X+pi
  for yp in [F(0),F(1),F(2),S,R,r,F(-3)]:
   assert rec(yp)!=0
  rr=rec.roots(); assert len(rr)==2 and all(m==1 for x,m in rr)
  yz=[x for x,m in rr]
  for marker in permutations(yz,2):
   recover(P,N,Den,S,R,r,marker)
   count['different']+=1
assert count=={'same':30,'different':60}
print('Constant M/X: 30 same-clock and 60 ordered regular distinct cases fail original receiver constraints.')
