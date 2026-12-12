from itertools import permutations
from math import prod
import sympy as s

X,t,u,p,a=s.symbols('X t u p a')
D5=132*X**5-330*X**4+300*X**3-120*X**2+20*X-1
F=X*D5
assert s.expand(D5.subs(X,1-X)+D5)==0
P0=-(1-X)*D5
assert P0.subs(X,0)==1 and P0.subs(X,1)==0
assert s.integrate(P0,(X,0,1))==s.integrate(F,(X,0,1))==s.Rational(1,42)

rt=-1/t
ru=(2*t-p)/(t*(p-2*u))
rp=(3*p**2-4*p*(u+t)+6*u*t)/(t*p*(p-2*u))
V=lambda x,r:(x-p)*(r*(x-p/2)+1-p/(2*t))
assert all(s.cancel(V(x,r))==0 for x,r in ((t,rt),(u,ru),(p,rp)))
Q=(t*p*u+((t-p)*(p-2*u)-p*u)*X)/(4*t*(p-2*u))
assert s.cancel(Q.subs(X,t)-(t-p)/4)==0
assert s.cancel(Q.subs(X,u)+ru*u*(u-p)/4)==0
assert s.cancel(Q.subs(X,0)-p*u/(4*(p-2*u)))==0
assert s.cancel(V(a,0)-(a-p)*(2*t-p)/(2*t))==0
print("exact paid-inlet, second advance, and origin-alias scalar identities")

q=113
assert all(q%i for i in range(2,11))
f=s.Poly(D5,X)
co=[int(c)for c in f.all_coeffs()]
roots=[k for k in range(q)if sum(c*pow(k,5-j,q)for j,c in enumerate(co))%q==0]
assert roots==[7,21,57,93,107] and 132%q!=0
df=s.Poly(s.diff(D5,X),X)
assert all(int(df.eval(r))%q != 0 for r in roots)
labels=[1]+roots
assert len(set(labels))==6 and 0 not in labels
gates=[
 [pp-2*tt for tt,pp in permutations(labels,2)if pp in roots],
 [3*pp*pp-4*pp*(uu+tt)+6*uu*tt for tt,uu,pp in permutations(labels,3)if pp in roots],
 [tt*pp*uu+((tt-pp)*(pp-2*uu)-pp*uu)*aa for tt,uu,pp,aa in permutations(labels,4)if pp in roots and aa in roots]
]
counts=[len(v)for v in gates]
products=[prod(v)%q for v in gates]
assert counts==[25,100,240] and all(v!=0 for v in products)
print("all fixed-label guards mod 113:",counts,products)
