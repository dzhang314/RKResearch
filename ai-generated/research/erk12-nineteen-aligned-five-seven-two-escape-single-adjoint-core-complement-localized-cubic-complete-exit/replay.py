
import sympy as S,flint as F,math
x,h,t,z=S.symbols("x h t z")
C=F.fmpz_mpoly_ctx.get(["h","t","z"])
def J(P):
  B=S.Poly(P,x);return sum(B.nth(j)*x**(j+1)/S.Integer(j+1)for j in range(B.degree()+1))
def prim(P):
  A=S.Poly(P,h,t,z).clear_denoms()[1].primitive()[1]
  return C.from_dict({k:int(v)for k,v in A.terms()})
f=x*(x-t)*(x-2*t)*(x-t*z);s=(1-x)**2*(x-h)**2
H2=prim(S.integrate(s*J(J(f)),(x,0,1)))
H3=prim(S.integrate(s*J(J(J(f))),(x,0,1)))
D=[-1,20,-120,300,-330,132]
J5=lambda y:y*sum(D[j]*sum(y**i*h**(j-1-i)for i in range(j))for j in range(1,6))
E=prim(S.Poly(16*J5(t*z)-z**3*(3*z*z-15*z+20)*J5(2*t),z).exquo(S.Poly(t*z*(z-2),z)).as_expr())
P=[a.resultant(b,'z')for a,b in [(E,H2),(E,H3),(H2,H3)]]
assert [a.degrees()for a in P]==[(10,11,0),(10,11,0),(4,5,0)]
print("exact inserted-echo projection t degrees 11, 11, and 5")
pr=491
hosts=[45,232,246,260,447]
assert sorted(int(v)for v,k in F.nmod_poly(D,pr).roots()if k==1)==hosts
for h0 in hosts:
  W=[]
  for A in P:
   vals=[0]*(A.degrees()[1]+1)
   for (i,j,k),c in A.to_dict().items():
    vals[j]=(vals[j]+int(c)*pow(h0,i,pr))%pr
   W.append(F.nmod_poly(vals,pr))
  assert [w.degree()for w in W]==[11,11,5]
  assert W[0].gcd(W[1]).gcd(W[2]).degree()==0
  print(f"p491 host {h0}: original three projections retain their degrees; common gcd 1")
print("inserted echo excluded; the complementary localized cubic chart is closed")
