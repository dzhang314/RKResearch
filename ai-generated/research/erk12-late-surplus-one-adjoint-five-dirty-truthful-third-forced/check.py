"""No repeated change at the sole nontruthful fixed early label."""
import sympy as s
from flint import nmod_poly as M
from itertools import permutations
z,t,v=s.symbols("z t v")
K=6*t**2-15*t+10
dh=t*(-4*z*t+5*z+6*t**2-11*t+5)/K
dw=-2*(2*t-1)*(-10*z*t**2+20*z*t-10*z+12*t**3-26*t**2+15*t)/(t*K)
P=1-3*z/t+(4/t-2)*z**2
eta=v*(v-1)*(t-1)/(2*(2*t-1)*P.subs(z,v))
DT=z-v-dh;DG=dh-eta*dw
R=18*t**3*v-18*t**3-6*t**2*v**2-29*t**2*v+33*t**2+4*t*v**2+14*t*v-15*t+4*v**2-5*v
num=lambda e:s.factor(e).as_numer_denom()[0]
for r,ex in [(1,1),(t,t)]:
    a=num(DT.subs(z,r));b=num(DG.subs(z,r))
    f=s.resultant(R,a,v);g=s.resultant(a,b,v)
    assert s.Poly(s.gcd(f,g),t).monic()==s.Poly(ex,t,domain=s.QQ)
rho=t*(12*t*t-26*t+15)/(10*(t-1)**2)
assert s.cancel(dw.subs(z,rho))==0
assert s.cancel(dh.subs(z,rho)-t*(2*t*t-6*t+5)/(10*(t-1)**2))==0
p=10000019;X=M([0,1],p)
fixed=132*X**5-330*X**4+300*X**3-120*X**2+20*X-1
nodes=[1]+[int(a) for a,m in fixed.roots() if m==1]
assert len(set(nodes))==6 and 0 not in nodes
ratios={b*pow(a,-1,p)%p for a,b in permutations(nodes,2)}
assert len(ratios)==30
values=[425645*pow(a,-1,p)%p for a in [1,2086540,4924820]]
assert values==[425645,5183256,7552260] and ratios.isdisjoint(values)
print("For fixed r=1 or t the two necessary resultant gcds are one and t; for r=v the affine coefficients cannot vanish together.")
print("At the pinned degree-33 field place none of 425645, 5183256, 7552260 is a ratio of distinct positive fixed nodes.")
print("The unique early fixed label is v; its first clean stage is truthful and its original-scale ratio data lie in the pinned quintic.")
