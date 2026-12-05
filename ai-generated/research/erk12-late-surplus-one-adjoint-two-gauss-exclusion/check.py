from collections import Counter
from itertools import combinations, permutations
from math import isqrt
import sympy as S

x, s, t = S.symbols("x s t")
zero = lambda e: S.factor(e) == 0
h = -s/(2*t-3*s)
lam, beta = h*(t-s), 4*s/3-2
gam = s*s-2-lam*s
P = x**3/(2*s)-3*x*x/4
Q = x*(x-s)*(x-t)
ws, wt = -s*s/4, t*t*(2*t-3*s)/(4*s)
assert zero(P.subs(x,s)-ws) and zero(P.subs(x,t)-wt)
a1, as_ = -2*wt, t**2*(t-s)/s**2
assert zero(a1+s*as_-t*t/2)
assert zero(ws*as_-h*(t-s)*wt)
assert zero(a1+s**3*as_-t**4/4-(gam+lam*t)*wt)
D = (-s*t+(3*s-t)*x)/(2*(3*s-2*t))
H = x**3*(x-2*s)/(8*s)
J = lambda f: S.integrate(f,(x,0,x))
assert zero(D-(h*(x-s)-(-S.Rational(3,4))*beta-(gam+lam*x)/(2*s)-2*P.subs(x,1)))
assert zero(H-J(P))
T = -(s+t)*beta + gam+lam*x+2*Q.subs(x,1)
assert zero(D*J(Q)+T*H-s*x**2*(x-s)*(x-t)**2/(4*(3*s-2*t)))
for y, v, d in ((0,0,-s*t/(2*(3*s-2*t))), (s,ws,s/2),
                (t,wt,t*(2*s-t)/(2*(3*s-2*t)))):
    assert zero(D.subs(x,y)-d) and zero(d*v-H.subs(x,y))
print("Forward rank identities, division guard, determinant and all three repeated-clock values: exact.")

p = 10000019
roots = [3024455,4487236,5000010,5512784,6975565]
r = 1116552
assert all(p%d for d in range(2, isqrt(p)+1))
def quint(v):
    return ((((132*v-330)*v+300)*v-120)*v+20)*v-1
assert 132%p and len(set(roots))==5 and all(not quint(v)%p for v in roots)
assert (5*r*r-3)%p==0 and r%p
half = pow(2,-1,p)
def gauss(v):
    return tuple(((1+v)+(1-v)*j*r)*half%p for j in (-1,0,1))

count=Counter()
for u in roots:
    for v,w in combinations(roots,2):
        # reflected labels: physical forward origin; dirty half; fixed set's other six; two triples
        y=[1, u*half%p, 0, *roots, *gauss(v), *gauss(w)]
        assert len(set(y))==14 and (1-y[1])%p
        xx=[(1-a)*pow((1-y[1])%p,-1,p)%p for a in y]
        assert xx[:2]==[0,1]
        for a,b in permutations(range(2,14),2):
            count['all']+=1
            if (xx[b]-2*xx[a])%p:continue
            if a<8 and b<8:count['two fixed']+=1
            elif (a==9 and y[b]==v) or (a==12 and y[b]==w):
                count['midpoint to own donor']+=1
            else:raise AssertionError((a,b,u,v,w))
assert count=={'all':6600,'two fixed':50,'midpoint to own donor':100}
print("Prime",p,"six-coordinate normalizations all units; 50 grids each preserve all 14 distinct labels.")
print("6,600 ordered pairs: 50 fixed/fixed and 100 Gauss midpoint/own-donor doublings, no others.")
