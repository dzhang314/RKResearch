
"""Exact singular q-first eleventh-position pole receipts."""
import sympy as s
r,z,x=s.symbols("r z x"); P=3*z*z-15*z+20
S5=lambda x:-(x*(z-2)**2+z*z-7*z+12)/P
D=lambda x:S5(x)+(3+z+r)/5
K=x*(x-2)*(x-z); Er=(x-1)*K
J=lambda f:s.integrate(s.expand(f),x)
Br=J(Er); B=J((x-r)*Er)
V=-B/D(x)
WR=s.factor(V.subs(x,r));M=V-5*Br; MR=s.factor(M.subs(x,r))
W0=lambda x:-x**3*(3*x*x-15*x+20)/12
theta=s.factor(WR-W0(r)-s.Rational(5,4)*r**2*(r-2)**2*(r-z))

assert s.cancel(theta-MR)==0
Pi=W0(x)+s.Rational(5,2)*(z+x-2*r)*Er+s.Rational(5,4)*K*s.diff(K,x)
assert s.cancel(Pi-5*Br-5*(x-r)*Er)==0
rr=(z-2)*(3*z-5)/(2*z-5)
sing=(z-3)*(z-2)**3*(3*z-5)**3*(z*z-6*z+10)*(9*z*z-46*z+60)/(12*(2*z-5)**6)
assert s.cancel(D(r).subs(r,rr))==0
assert s.cancel(B.subs(x,r).subs(r,rr)-sing)==0
assert s.discriminant(z*z-6*z+10,z)==-4
assert s.discriminant(9*z*z-46*z+60,z)==-44
C=s.symbols("C")
kk=x*(x-2)*(x-3)
er=(x-1)*kk
ee=(x-4)*er
wx=x*x*(x-4)*(2*x*x-8*x+9)/6
mx=-x*x*(x-3)*(x-2)*(4*x-9)/6
assert s.cancel(B.subs({z:3,r:4})+D(x).subs({z:3,r:4})*wx)==0
assert s.cancel(wx-5*Br.subs(z,3)-mx)==0
tau=(-56-60*C)*C/16
f=s.factor((C-(x-4)*tau)*mx-kk**2/2)
g=s.factor((C-s.Rational(9,2)*tau)*ee-s.Rational(3,2)*(-tau*mx-kk*s.diff(kk,x)-5*C*er))
G7=12*x**7-476*x**6+3663*x**5-12046*x**4+20669*x**3-20038*x*x+8760*x+3456
assert s.cancel(s.resultant(s.fraction(f)[0],s.fraction(g)[0],C)+720*x**6*(x-4)*(x-3)**4*(x-2)**4*G7)==0
z=x
G=G7
D=[-1,20,-120,300,-330,132]
PQ=[c*(2*3**i-9*2**i) for i,c in enumerate(D)]
PR=[c*(4*z**i+z*(z-1)*(z-4)*(2*z*z-8*z+9)*2**i) for i,c in enumerate(D)]
def at_prime(p):
 xpoly=lambda p:s.Poly(p,z,modulus=prime)
 prime=p
 gp=xpoly(G)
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



expected={13:[(7,[2,-1,-6,-2,0,-1])],29:[(7,[-8,14,2,-13,4,4,4])]}
for pr,expected_factors in expected.items():
 out=at_prime(pr)
 assert out is not None and [(degree,res) for degree,res,_ in out]==expected_factors
 gg=s.Poly(G,z,modulus=pr)
 assert gg.degree()==7 and gg.is_irreducible
 assert all(s.Poly(g,z,modulus=pr).gcd(gg).degree()==0 for g in (12,z,z-1,z-2,z-3,z-4))
 print(pr,out)
