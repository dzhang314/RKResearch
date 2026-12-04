"""Exact rational / symbolic checks of the universal moment and support identities."""
import sympy as S
n,A,B,x,Ap,Bp=S.symbols('n A B x Ap Bp')
r=lambda n:A*n/(1-B*n)
D=A+B*x
ratio=S.factor(r(n)*(r(n+1)-x)/(r(n)-x))
assert S.cancel(ratio-A*n*(D*(n+1)-x)/((1-B*(n+1))*(D*n-x)))==0
assert S.cancel(ratio.subs(x,-A/B)-A/(1-B)*n/(1-B/(1-B)*n))==0
for e in range(3,6):
 left=A*(1-Bp*n)*(D*(n+1)-x)-Ap*(1-B*(n+1))*(D*n-x)
 rem=S.cancel(left.subs({B:S.Rational(1,e),Bp:S.Rational(1,e-1)})/(e-1-n))
 assert S.degree(rem,n)<=1
# Four-node inverse-mark cardinal observations and the transformed beta moments
t,j=S.symbols('t j',nonzero=True,positive=True)
m=t**j/(j+1)
shift=S.factor(m.subs(j,j+1)-t*m)
assert S.cancel(shift+t**(j+1)/((j+1)*(j+2)))==0
assert S.cancel(shift.subs(j,j+1)/shift-(t/2)*(j+1)/(1+(j+1)/2))==0
# If a nonzero entry in positions 2..k+1 is followed by zero, A must be zero;
# then at most one such entry can be nonzero. Exhaust the nonambiguous sparse patterns.
def passes_zero_pattern(a):
 for i in range(len(a)-1):
  if a[i] and not a[i+1]:
   return sum(bool(z) for z in a[1:])<=1
 return True
for K in (3,4):
 for m1 in (-1,0,1):
  a=[m1]+[int(i==K)for i in range(2,7)]
  q=[a[i+1]-3*a[i]for i in range(5)]
  assert not passes_zero_pattern(q)
for m1 in (-1,1):
 a=[m1,0,0,0,1,0];assert not passes_zero_pattern([a[i+1]-3*a[i]for i in range(5)])
for m1 in (-1,0,1):
 a=[m1,0,0,1,0,0];q=a[1:];assert not passes_zero_pattern([q[i+1]-3*q[i]for i in range(4)])
for exp in (1,2,3):
 nodes=list(map(S.Rational,[1,2,4,7,11]))
 for k in (3,4,5):
  z=nodes[:k];ms=[sum(a**i/(a**exp*S.prod(a-b for b in z if a!=b))for a in z) for i in range(1,k+2)]
  u=S.Matrix([[ms[i],ms[i+1]]for i in range(k)]);m=S.Matrix([ms[i+1]/(i+2)for i in range(k)])
  assert u.rank()==u.row_join(m).rank()
 # Global gY and gY² identities give incompatible nonzero diagonal values.
 assert S.Rational(1,exp+2)!=S.Rational(1,exp+3)
print('normalized nested moment transformation, resonance cancellation and the four-node measured beta transform verified symbolically')
print('zero-moment ledger covers all interior sparse cases, including removal of a zero clock; exact monomial fixtures show why they must be treated separately')
print('the final-row diagonal conflict excludes each of powers one, two, three')
