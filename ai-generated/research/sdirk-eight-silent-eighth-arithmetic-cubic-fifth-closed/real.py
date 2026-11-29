"""Exact rational Sturm isolation, independent of the finite field sieve."""
from flint import fmpq as Q,fmpq_poly as P
f=P([-7,160,7120,-276000,3015840,-13036800,23385600,-16934400,2822400])
a=P([Q(157,140),-Q(58,7),18,-12,-12]);b=P([-Q(111,70),Q(82,7),-Q(180,7),24,-24])
assert f==-19600*(a*a-b*b/2)
def chain(p):
 q=p.derivative();ch=[p]
 while q:ch.append(q);p,q=q,-(p%q)
 return ch
def v(ls):
 ls=[1 if x>0 else -1 for x in ls if x];return sum(l!=r for l,r in zip(ls,ls[1:]))
ch=chain(f);st=[-26,112,231,4314]
neg=v([h.leading_coefficient()*(-1)**h.degree() for h in ch]);pos=v([h.leading_coefficient() for h in ch]);assert neg-pos==4
print('Sturm variations at negative/positive infinity:',neg,pos,'exactly four distinct real diagonals')
def sign(x):return 1 if x>0 else -1
for j,k in enumerate(st):
 l,r=Q(k,1000),Q(k+1,1000)
 assert f(l)*f(r)<0 and v([h(l) for h in ch])-v([h(r) for h in ch])==1
 assert all(v([h(l) for h in chain(z)])==v([h(r) for h in chain(z)]) for z in (a,b))
 ts=sign(-a(l)/b(l));assert ts==(1 if j<2 else -1)
 print('diagonal in ('+str(l)+', '+str(r)+'):', 'positive t' if ts==1 else 'negative t','; cubic-compatible fifth is explicitly excluded by the full monic gate')
