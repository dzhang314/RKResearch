
"""Exact complementary singular q-first eleventh-row proof."""
import sympy as s
a,x,u=s.symbols("z x X")
P=3*a*a-15*a+20
S5=lambda x: -(x*(a-2)**2+a*a-7*a+12)/P
La=lambda x:5*S5(x)+3+a
r=s.factor(-La(x))
K=lambda x:x*(x-2)*(x-a)
Er=lambda x:(x-1)*K(x)
J=lambda f:s.integrate(s.expand(f),u)
Br=J(Er(u));B1=J(u*Er(u))
Bstar=lambda X:s.factor((B1+La(u)*Br).subs(u,X))
Q=s.fraction(s.factor(Bstar(x)/(x*x*(x-2)*(x-a))))[0]
D=lambda y:s.factor((r+La(y))/5)
Dr=D(r)
Bs=Bstar(r)
Mr=s.factor(-Bs/Dr)
C=s.factor(K(r)**2/(2*Mr))
V=s.factor(r+r*(r-1)*(2*a+1-3*r-5*C))
tau=s.factor(V*(r-2)*(r-a)/Mr)
Ac=s.factor(C-(x-r)*tau)
Mt=s.factor(K(x)**2/(2*Ac))
D1=D(1);U=s.factor(1+5*D1-r)
E=(x-r)*Er(x)
gate=s.factor((C-U*tau)*E+D1*(tau*Mt+K(x)*s.diff(K(x),x)+5*C*Er(x)))
num,den=s.fraction(gate)
actual=s.factor_list(num)[1][-1][0]
monom=x*(x-1)*(x-2)*(x-a)*a*(2*x*a-5*x-3*a*a+11*a-10)
assert not s.cancel(num/(monom*actual)).free_symbols
assert s.degree(actual,x)==9 and s.degree(actual,a)==25
assert s.cancel(r-x-a*(2*x*a-5*x-3*a*a+11*a-10)/P)==0
g=s.resultant(Q,actual,x)

R45=[q for q,m in s.factor_list(g)[1] if s.degree(q,a)==45][0]
assert s.Poly(R45,a).LC()==188286357654
rest=a**7*(a-2)**2*(3*a-5)**2*(a-3)**3*(3*a*a-9*a+4)*(9*a*a-46*a+60)**3
assert not s.cancel(g/(rest*R45)).free_symbols
assert s.discriminant(9*a*a-46*a+60,a)==-44
assert s.cancel(Q.subs(a,3)+2*(x-4)*(4*x-9))==0
assert s.cancel(r.subs(a,3).subs(x,4)-4)==0
assert s.cancel(Q.subs(a,s.Rational(5,3))-2*x*(8*x-15)/3)==0
assert gate.subs({a:3,x:s.Rational(9,4)})==s.Rational(1080783,5218304)
assert gate.subs({a:s.Rational(5,3),x:s.Rational(15,8)})==s.Rational(11625821375,61033414656)
small=3*a*a-9*a+4
smallq=s.Poly(Q,x)
pa=[s.rem(c,small,a) for c in smallq.all_coeffs()]
assert pa[0]==0
xsmall=s.rem(-pa[-1]*s.invert(pa[-2],small,a),small,a)
diffsmall=s.rem(actual.subs(x,xsmall),small,a)
assert s.cancel(xsmall-12*a/29-36/s.Integer(29))==0
assert s.gcd(diffsmall,small)==1

# Polynomial field receptacles for reduction of actual z and x.
import warnings
from sympy.utilities.exceptions import SymPyDeprecationWarning
warnings.filterwarnings("ignore",category=SymPyDeprecationWarning)
RD=[-1,20,-120,300,-330,132]
def scan(pr):
 pol=lambda v:s.Poly(v,a,modulus=pr)
 large=pol(R45)
 if large.degree()!=45: return "degree"
 fs=large.factor_list()[1]
 if any(m!=1 for _,m in fs):return "not squarefree"
 if large.gcd(pol(3*a*a-9*a+4)).degree(): return "q leader"
 out=[]
 for f,m in fs:
  zero=f-f; one=pol(1); aa=pol(a)
  M=lambda a,b:(a*b).rem(f)
  pow_=lambda val,n:s.Poly(1,a,modulus=pr) if n==0 else (M(pow_(val,n//2),pow_(val,n//2)) if n%2==0 else M(val,pow_(val,n-1)))
  def trimv(v):
   while len(v)>1 and v[-1]==zero:v.pop()
   return v
  def rem(A,B):
   A=list(A); inv=s.invert(B[-1],f)
   while len(A)>=len(B) and (len(A)>1 or A[0]!=zero):
    j=len(A)-len(B); m=M(A[-1],inv)
    for i,b in enumerate(B): A[j+i]-=M(m,b)
    trimv(A)
   return A
  def vec(q):return trimv([pol(c).rem(f) for c in s.Poly(q,x).all_coeffs()[::-1]])
  def gcd(A,B):
   while len(B)>1 or B[0]!=zero: A,B=B,rem(A,B)
   return trimv(A)
  d=gcd(vec(Q),vec(actual))
  if len(d)<=1:out.append([f.degree(),"no common x"]);continue
  if len(d)!=2:return ["x gcd",f.degree(),len(d)-1]
  xx=M(-d[0],s.invert(d[-1],f))
  def eva(h):
   co=[pol(c).rem(f) for c in s.Poly(h,x).all_coeffs()]
   b=zero
   for v in co:b=M(b,xx)+v
   return b
  def er(h):
   num,den=s.fraction(s.cancel(h))
   return M(eva(num),s.invert(eva(den),f))
  try:
   assert er(P)!=zero and er(Dr)!=zero
   rr0=er(r);wr=er(Mr+5*Br.subs(u,r))
  except s.polys.polyerrors.NotInvertible:return ["clock divisor",f.degree()]
  A=[M(pol(c),M(pol(8),pow_(aa,i))-M(pol(2**i),M(pol(a*a*(a-1)),pol(P)))) for i,c in enumerate(RD)][::-1]
  B=[M(pol(c),pow_(rr0,i+1)+M(pol(3*pow(2,-1,pr)*2**i),M(rr0-one,wr))) for i,c in enumerate(RD)][::-1]
  mat=[]
  for v in (A,B):
   for i in range(5):mat.append([v[j-i] if 0<=j-i<=5 else zero for j in range(10)])
  dt=one
  for i,row in enumerate(mat):
   j=next((j for j in range(i,10) if mat[j][i]!=zero),10)
   if j==10:dt=zero;break
   if i!=j:mat[i],mat[j]=mat[j],mat[i];dt=-dt
   val=mat[i][i]; dt=M(dt,val);iv=s.invert(val,f)
   for j in range(i+1,10):
    q=M(mat[j][i],iv);mat[j]=[b-M(q,c) for b,c in zip(mat[j],mat[i])]
  if dt==zero:return ["marker zero",f.degree()]
  out.append([f.degree(),int(dt.LC()),dt.degree(),int(dt.TC())])
 return out

expected={17:[[2,-5,1,5],[4,-4,3,-6],[18,4,17,-6],[21,-8,20,-1]],41:[[18,16,17,-4],[27,-19,26,20]]}
for p,cases in expected.items():
 out=scan(p)
 assert out==cases
 print(p,out)
