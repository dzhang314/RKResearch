from sympy import QQ,ZZ
from sympy.polys.rings import ring
R,r,z=ring('r,z',QQ);o=R.one
T=[0,-o,20*z,-120*z*z,300*z**3,-330*z**4,132*z**5]
L=[v*z**i for i,v in enumerate((1,-42,420,-1680,3150,-2772,924))]
v=sum(i*T[i]*(r**(i-1)-r**3*(6*r*r-15*r+10)) for i in range(1,7)).exquo(r-1)
Q=6*r*r-15*r+10
D,S,P=(Q+1)*v+Q*(r-1)**2,(Q+r)*v+(1+r)*Q*(r-1)**2,r*Q*(r-1)**2
N=[a*sum(L)-b*sum(T) for a,b in zip(T,L)]
A=sum(a*r**i for i,a in enumerate(N)).exquo(r-1)
N=[sum(N[i:]) for i in range(1,7)]
# Monic-rem via pseudo-remainder, dropping the forbidden D.
for k in range(len(N)-1,1,-1):
  h=N.pop()
  N=[D*a for a in N]
  N[-1]+=S*h
  N[-2]-=P*h
E,Z,U=ring('z,r',ZZ)
def st(a):
 for f in (r,r-1,z,D,sum(T),sum(L)):
  while a and not a.rem(f):a=a.exquo(f)
 return a.clear_denoms()[1].set_ring(E).primitive()[1]
a,b,c=map(st,(A,*N))

# Both r-polynomials are genuine integer resultants after clearing only
# factors that are nonzero in the asserted comparison.
assert (a.degrees(),b.degrees(),c.degrees()) == ((10,5),(25,24),(29,24))
g0=a.resultant(b).primitive()[1]
g1=a.resultant(c).primitive()[1]
g=g0.gcd(g1).primitive()[1]
assert g0.degree()==365 and g.degree()==55 and g.monic()==g.ring.gens[0]**55
print("noncritical distinct: exact primitive gcd r^55; r != 0",flush=True)
