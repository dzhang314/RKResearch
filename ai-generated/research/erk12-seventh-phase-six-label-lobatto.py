"""Exact split-place checks for the rank-sixteen six-label Lobatto case."""
from sympy import symbols, Poly
from itertools import permutations
from math import prod

p=181
x=symbols('x')
def D(t): return 132*t**5-330*t**4+300*t**3-120*t*t+20*t-1
rt=[i for i in range(p) if D(i)%p==0]
assert rt==[52,81,91,101,130]
def P(f): return Poly(f,x,modulus=p)
def F(r,t): return -24*t**5+(30*r+45)*t**4-(60*r+20)*t**3+30*r*t*t
def H(r,t): return -4*t**6+(6*r+9)*t**5-(15*r+5)*t**4+10*r*t**3
def derivative(a,b,c,d):
    return 2*(a-b)*(a-c)*(a-d)+2*a*(a-c)*(a-d)+a*(a-b)*(2*a-c-d)
def secant(a,b,c,d):
    return b*(6*b*b-15*a*b+10*a*a)*(c-a)*(d-a)+a**3*(c-b)*(d-b)
def cyc(a,b,c):
    def f(t): return -24*t**3+(30*b+45*a)*t*t-(60*a*b+20*a*a)*t+30*a*a*b
    return f(a)*(b-c)**2+f(b)*(a-c)**2+f(c)*(a-b)**2
assert prod(secant(*v) for v in permutations(rt,4))%p==108
assert prod(cyc(*v) for v in permutations(rt,3))%p==145
assert prod(2*c-a for a,c in permutations(rt,2))%p==10
assert prod(15*b-7*c for b,c in permutations(rt,2))%p==175
for b,c,d in permutations(rt,3):
    f=P(derivative(x,b,c,d))
    assert f.degree()==3 and f.gcd(P(secant(x,b,c,d))).degree()==0
for a,c,d in permutations(rt,3):
    f=P(derivative(x,a,c,d))
    assert f.degree()==3 and f.gcd(P(secant(a,x,c,d))).degree()==0
for v,w in permutations(rt,2):
    q=P(3*x*x-2*(v+w)*x+v*w)
    assert all(q.gcd(P(z)).degree()==0 for z in (cyc(x,v,w),cyc(v,x,w),cyc(v,w,x)))
def det(rows):
    a,b,c=rows
    return a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0])
for first_unknown,expected in ((True,3),(False,5)):
    vals=[]
    for a,b,d in permutations(rt,3):
        # If first is unknown, a on this line is the proper third clock.
        scale=2*a if first_unknown else a
        inv=pow(scale,-1,p)
        rr=b*inv%p
        ss=pow(2,-1,p)
        dd=d*inv%p
        reads=[rr,ss,dd] if first_unknown else [1,rr,dd]
        vals.append(det([[F(rr,t),t*F(rr,t),H(rr,t)] for t in reads]))
    assert prod(vals)%p==expected
print('PASS: both local-marker statuses and all first-four branches')
