
import sympy as s
import warnings
from sympy.utilities.exceptions import SymPyDeprecationWarning
warnings.filterwarnings("ignore", category=SymPyDeprecationWarning)
Z,X,T,U=s.symbols("z x r v")
P=3*Z**2-15*Z+20
S5=lambda x: -(x*(Z-2)**2+Z*Z-7*Z+12)/P
L=lambda x: -(x-2)*(3*Z-8)/P
J=lambda p:s.integrate(s.expand(p),X)
K=X*(X-2)*(X-Z)
Er=(X-1)*K
E=(X-T)*Er
EN=(X*(X-2)*(X-Z)*(X-T),X*(X-1)*(X-Z)*(X-T),X*(X-1)*(X-2)*(X-T),Er)
names=(s.Integer(1),s.Integer(2),Z,T)
Ed=[e.subs(X,y) for e,y in zip(EN,names)]
Wq=-Z**3*P/12
Ws=Z**2*(Z-1)*(3*Z-7)/3
Wp=-s.Rational(4,3)
Vs=Z**2*(2-Z)
d=lambda x:S5(x)+(3+Z+T)/5
M1u=(T*T-U)/2; M2u=(T**3-U)/3; M3u=(T**4+U*(T-2))/4
Wu=s.factor(T**5-5*((Z+3)*M3u-(3*Z+2)*M2u+2*Z*M1u)+U*(T*T+T-3))
def Aw(pool,W):
 A=(W+pool[0]-(T-2)*U*pool[3])/((Z-2)*Vs)
 B=(pool[0]+Vs*A+U*pool[3])/4
 return s.factor(A*Ws+pool[3]*Wu+(pool[1]-B)*Wp+(pool[2]-A)*Wq)
coeffs=[s.factor(Aw([int(j==i) for j in range(4)],0)) for i in range(4)]
wcoeff=Aw([0]*4,1)
G=s.Poly(27*Z**11-405*Z**10+2592*Z**9-9076*Z**8+20536*Z**7
         -50304*Z**6+185640*Z**5-566800*Z**4+1064000*Z**3
         -1131200*Z**2+592000*Z-96000,Z)
Wr=None
for pole in (1,T):
   x=T if pole==1 else s.Integer(1)
   rval=s.factor(s.solve(d(pole),T)[0])
   xval=s.factor(x.subs(T,rval))
   dv=s.factor(d(x).subs(T,rval))
   B=s.factor(J(E).subs(X,xval).subs(T,rval))
   Br=s.factor(J(Er).subs(X,xval))
   W=s.factor(-B/dv)
   D=s.factor(W-5*Br)
   C=s.factor(K.subs(X,xval)**2/(2*D))
   V=s.factor((T+T*(T-1)*(2*Z+1-3*T-5*C)).subs(T,rval))
   kap=s.factor(C/(Z-1) if x==1 else C/((rval-2)*(rval-Z)*V))
   coeff=[s.factor(g.subs({T:rval,U:V})) for g in coeffs]
   wc=s.factor(wcoeff.subs({T:rval,U:V}))
   den=[s.factor(g.subs(T,rval)) for g in Ed]
   pool=[s.factor((J(g).subs(X,xval).subs(T,rval)-W/5)/h) for g,h in zip(EN,den)]
   clean=s.factor(sum(a*b for a,b in zip(coeff,pool))+(wc-L(xval))*W)
   diff_pool=[s.factor(-1/(5*h)-(kap if nv==x else 0)) for h,nv in zip(den,names)]
   diff=s.factor(sum(a*b for a,b in zip(coeff,diff_pool))+wc+kap*W-L(pole).subs(T,rval))
   if pole==1:
      assert s.Poly(s.fraction(diff)[0],Z).monic()==G.monic()
      Wr=W
   else:
      assert s.cancel(diff-(Z-1)/2)==0

rt=-(Z-2)*(3*Z*Z-10*Z+10)/P
D=[-1,20,-120,300,-330,132]
# Two exact polynomial coefficient rows in t; no degree assumption for finite evaluation.
PQ=[s.cancel(a*(8*Z**i-Z**2*(Z-1)*P*2**i)) for i,a in enumerate(D)]
PR=[s.cancel(a*(rt**(i+1)-2*(rt-1)*Wr/Wp*2**i)) for i,a in enumerate(D)]
def at_prime(p):
 xpoly=lambda p:s.Poly(p,Z,modulus=prime)
 prime=p
 gp=xpoly(G.as_expr())
 fs=gp.factor_list()[1]
 if any(m!=1 for _,m in fs):return None
 res=[]
 for f,m in fs:
  zero=f-f; one=xpoly(1)
  def ev(a):
   n,d=s.fraction(s.cancel(a))
   return (xpoly(n)*s.invert(xpoly(d),f)).rem(f)
  def mul(a,b):return (a*b).rem(f)
  def det(M):
   g=one
   for i,row in enumerate(M):
    j=next((j for j in range(i,len(M)) if M[j][i]!=zero),len(M))
    if j==len(M):return zero
    if i!=j:M[i],M[j]=M[j],M[i];g=-g
    den=M[i][i]; g=mul(g,den);inv=s.invert(den,f)
    for j in range(i+1,len(M)):
     q=mul(M[j][i],inv)
     M[j]=[b-mul(q,c) for b,c in zip(M[j],M[i])]
   return g
  try: A=[ev(c) for c in PQ][::-1];B=[ev(c) for c in PR][::-1]
  except s.polys.polyerrors.NotInvertible:return None
  M=[]
  for a in (A,B):
   for i in range(5):M.append([a[j-i] if 0<=j-i<=5 else zero for j in range(10)])
  d=det(M)
  res.append((f.degree(),list(map(int,d.all_coeffs())),str(f.as_expr())))
 return res

expected={7:[(3,[1,-2]),(8,[3,3,-1,-3,1,-2,-3,-3])],13:[(1,[-4]),(3,[6,-4,-4]),(7,[4,-5,-5,0,-2,-3])]}
for p,guards in expected.items():
 found=at_prime(p)
 assert found is not None and [(a,b) for a,b,_ in found]==guards
 print(p,found)
