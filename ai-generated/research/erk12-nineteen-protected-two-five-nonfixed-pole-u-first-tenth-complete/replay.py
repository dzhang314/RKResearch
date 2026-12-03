
"""Exact u-first tenth-position obstruction and all residue factors."""
import sympy as s
import warnings
from sympy.utilities.exceptions import SymPyDeprecationWarning
warnings.filterwarnings("ignore", category=SymPyDeprecationWarning)
a,b,e,d,X=s.symbols("a b e d X")
P=lambda y:3*y*y-15*y+20
W=lambda y:-y**3*P(y)/12
S=e+d; U=e*d
M=lambda x,k:x**(k+1)/(k+1)
def s5(x):
 m4=(x**5-W(x))/5
 return ((3+S)*m4-(2+3*S+U)*M(x,3)+(2*S+3*U)*M(x,2)-2*U*M(x,1)-x**6/6)/W(x)
bval=(8*a-20)/(3*a-8)
eval=2*a*(5-2*a)/(a*a-10*a+20)
aff=s.factor(((s5(a)+1)/(a-2)-(s5(b)+1)/(b-2)).subs(b,bval))

affE=s.factor(aff.subs(e,eval))
assert s.cancel(affE-3*(a-2)*(3*a-10)*((5*a*a-26*a+36)*d-4*P(a))/(4*(a*a-10*a+20)*P(a)))==0

dv=[s.factor(z) for z in s.solve(affE,d)]
assert len(dv)==1 and s.cancel(dv[0]-4*P(a)/(5*a*a-26*a+36))==0
Sc=lambda x:2+2*(x-2)*(a-2)**2/P(a)
ca=(Sc(e)+s.Rational(2,5)-s.Rational(4,5)*(b+2))/(a-b)
cb=s.Rational(4,5)-ca
ak=ca/(a*a*(a-2)**2);bk=cb/(b*b*(b-2)**2)
E=lambda x:x*(x-1)*(x-2)*(x-e)*(x-d)
contrast=-1+(e-2)*(s5(a)+1)/(a-2)+(3+e+d)/5-ak*E(a)-bk*E(b)
contrast=s.factor(contrast.subs(b,bval).subs(e,eval))
G4=3*a**4-6*a**3-84*a*a+360*a-400
assert s.cancel(contrast.subs(d,dv[0])+2*P(a)*G4/(5*(a*a-10*a+20)**2*(5*a*a-26*a+36)))==0
assert s.discriminant(P(a),a)==-15
assert s.discriminant(5*a*a-26*a+36,a)==-44
L=lambda e:-(e-2)*(3*a-8)/P(a)
la=lambda e:4*L(e)+Sc(e)+2
assert s.cancel(la(1)-10*(a-2)**2/P(a))==0
assert s.cancel(la(eval))==0

z=a
G=G4
bv=bval
ev0=eval
dv0=dv[0]
D=[-1,20,-120,300,-330,132]
rows=lambda y:[s.cancel(c*(8*(2-ev0)*y**i-(y-ev0)*y*y*P(y)*2**i)) for i,c in enumerate(D)]
PQ=rows(z);PR=rows(bv)
finite_guards=[z,z-2,2*z-5,3*z-8,3*z-10,P(z),z*z-10*z+20,5*z*z-26*z+36,bv,bv-2,bv-z,P(bv),ev0,ev0-1,ev0-2,ev0-z,ev0-bv,dv0,dv0-1,dv0-2,dv0-ev0]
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
  try:
   assert all(ev(g)!=zero for g in finite_guards)
   A=[ev(c) for c in PQ][::-1];B=[ev(c) for c in PR][::-1]
  except s.polys.polyerrors.NotInvertible:return None
  M=[]
  for a in (A,B):
   for i in range(5):M.append([a[j-i] if 0<=j-i<=5 else zero for j in range(10)])
  d=det(M)
  res.append((f.degree(),list(map(int,d.all_coeffs())),str(f.as_expr())))
 return res


expected={13:[(2,[-3,-1]),(2,[3,-1])],23:[(4,[-2,-6,-10,3])]}
for pr,expected_factors in expected.items():
 out=at_prime(pr)
 assert out is not None and [(degree,res) for degree,res,_ in out]==expected_factors
 print(pr,out)
