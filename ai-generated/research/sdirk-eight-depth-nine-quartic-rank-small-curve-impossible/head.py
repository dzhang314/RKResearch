"""True local quadratic centers/radii and exact comparison with the small original projection."""
from certify import input_,V,ZZ
import sympy as m
s,u,v,g,S,p,X=m.symbols('s u v g S p X');b=1+2*s-s*s;k=4*s-b*(2-s);j=4*s**3-12*s*s+3*s+2;t=-b*j/k;d=(s-2)*(s-1)**2/k;n=2-s-d*s
D=1+n*(X-1)+d*(X-1)**2
for x,y in [(1,1),(1+s,b),(1+2*s,t)]:assert m.factor(D.subs(X,x)-y)==0
r=s*(2*s-1)/(s-1)**2;h=s**3*(2*s*s-6*s+3)/((s-2)*(s-1)**4)
assert m.factor(D/d-((X-r)**2-h))==0
def sym(y):
 q,err,terms=m.symmetrize(m.fraction(m.factor(y))[0],(u,v),formal=True);assert err==0;return q.subs({terms[0][0]:S,terms[1][0]:p})
E=sym((h.subs(s,u)-h.subs(s,v))/(u-v));G=sym(1-g*(r.subs(s,u)+r.subs(s,v)));C0=m.cancel(m.resultant(E,G,p)/(S-2)**5);P=m.Poly(C0,g,S)
C=input_()[2];rec=V.A.from_dict({ix:int(a)for ix,a in P.terms()});assert C==rec
assert m.factor(E.subs(S,2)+2*(p-1)**2*(3*p*p-2*p-4))==0
assert m.factor(G.subs(S,2)+(p-1)*(4*g*p-6*g-p+1))==0
assert m.resultant(3*p*p-2*p-4,4*g*p-6*g-p+1,p)==-4*g*g+16*g-3 and m.factor(C0.subs(S,2)+2*g*(4*g*g-16*g+3))==0
print('both original head quadratics normalized to monic: true vertices and squared root radii; original pi-resultant = (sigma-2)^5 C; sigma=2 carried separately by 4g^2-16g+3; C is the same original (4,3) rank-loss factor')
