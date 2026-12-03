
"""Exact latent-factor saturation of the regular q-first eleventh pole."""
import sympy as s
z,x,r,Y=s.symbols("z x r Y")
P=3*z*z-15*z+20
S5=lambda X:-(X*(z-2)**2+z*z-7*z+12)/P
La=lambda X:5*S5(X)+3+z
D=lambda y:(r+La(y))/5
K=lambda x:x*(x-2)*(x-z)
Er=lambda x:(x-1)*K(x)
E=lambda x:(x-r)*Er(x)
J=lambda p:s.integrate(s.expand(p),Y)
Br=J(Er(Y));B1=J(Y*Er(Y))
Q=s.factor((B1+La(Y)*Br)/(Y*Y*(Y-2)*(Y-z))*12*P)
Bstar=lambda y: y*y*(y-2)*(y-z)*Q.subs(Y,y)/(12*P)
Mr=s.factor(-Bstar(r)/D(r))
C=s.factor(K(r)**2/(2*Mr))
V=s.factor(r+r*(r-1)*(2*z+1-3*r-5*C))
T=s.factor(V*(r-2)*(r-z)/Mr)
A0=s.factor(-(C-(x-r)*T)*Q.subs(Y,x)-6*P*D(x)*(x-2)*(x-z))
A=s.factor(A0/(x-r))
A_num=s.fraction(A)[0]; A_den=s.fraction(A)[1]
D1=D(1);U=s.factor(1+5*D1-r)
B=s.factor((C-U*T)*(x-r)*(x-1)*D(x)-D1*(T*x*Q.subs(Y,x)/(12*P)-(s.diff(K(x),x)+5*C*(x-1))*D(x)))
B_num=s.fraction(B)[0]; B_den=s.fraction(B)[1]
facA=next(f for f,m in s.factor_list(A_num)[1] if s.degree(f,x)>0)
facB=next(f for f,m in s.factor_list(B_num)[1] if s.degree(f,x)>1)
assert not s.cancel(A_num/facA).free_symbols
assert not s.cancel(B_num/((x-r)*facB)).free_symbols
assert s.cancel(A0.subs(x,r))==0 and s.cancel(B.subs(x,r))==0
R=s.resultant(facA,facB,x)

S2=next(f for f,m in s.factor_list(R)[1] if s.degree(f,r)==2)
S16=next(f for f,m in s.factor_list(R)[1] if s.degree(f,r)==16)
assert not s.cancel(R/(z*S2*S16)).free_symbols
assert s.cancel(s.resultant(Q.subs(Y,x),s.fraction(s.cancel(D(x)))[0],x)-S2)==0
a2,a1,a0=s.Poly(facA,x).all_coeffs()
b2,b1,b0=s.Poly(facB,x).all_coeffs()
top=s.factor(a2*b1-b2*a1)

Zr=s.resultant(S2,top,r)
G43=[q for q,m in s.factor_list(Zr)[1] if s.degree(q,z)==43][0]
factors=z**8*(z-3)**4*(z-2)**14*(3*z-5)**2*P**6*(3*z*z-9*z+4)**2*(9*z*z-46*z+60)**4
assert not s.cancel(Zr/(factors*G43)).free_symbols
assert s.discriminant(9*z*z-46*z+60,z)==-44
assert s.Poly(s.gcd(S2.subs(z,3),top.subs(z,3)),r).monic().as_expr()==r-4
assert s.Poly(s.gcd(S2.subs(z,s.Rational(5,3)),top.subs(z,s.Rational(5,3))),r).monic().as_expr()==r
pol0=3*z*z-9*z+4
lc,mc,cc=[s.rem(co,pol0,z) for co in s.Poly(S2,r).all_coeffs()]
assert lc==0
rs=s.rem(-cc*s.invert(mc,pol0,z),pol0,z)
assert s.cancel(rs-s.Rational(119,87)+19*z/29)==0
assert s.gcd(s.rem(top.subs(r,rs),pol0,z),pol0)==1
a=z
x=r
actual=top
Q=S2
R45=G43
# Polynomial field receptacles for reduction of actual z and x.
import warnings
from sympy.utilities.exceptions import SymPyDeprecationWarning
warnings.filterwarnings("ignore",category=SymPyDeprecationWarning)
RD=[-1,20,-120,300,-330,132]
def scan(pr):
 pol=lambda v:s.Poly(v,a,modulus=pr)
 large=pol(R45)
 if large.degree()!=43: return "degree"
 fs=large.factor_list()[1]
 if any(m!=1 for _,m in fs):return "not squarefree"
 if large.gcd(pol(s.Poly(Q,x).LC())).degree(): return "q leader"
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
   rr0=xx;wr=er(Mr+5*Br.subs(Y,r))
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


expected={23:[[2,4,1,10],[3,10,2,8],[17,4,16,0],[21,-3,20,0]],41:[[4,11,3,-5],[39,-14,38,-14]]}
for p,cases in expected.items():
 out=scan(p)
 assert out==cases
 print(p,out)
