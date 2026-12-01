"""Exact certificates for the inherited six-row monogenic rank-four obstruction."""
from math import prod
from sympy import Matrix, Poly, Rational as Q, cancel, interpolate, symbols

x,h=symbols("x h")
O=Q(0)
C=list(map(Q,("0","1/4","1/2","3/4","1","1")))
H=list(map(Q,("0","1/384","-1/48","1/128","-1/84","0")))
A=Matrix([[Q(v) for v in row.split()] for row in (
    "0 0 0 0 0 0",
    "1/8 1/8 0 0 0 0",
    "-1/12 2/3 -1/12 0 0 0",
    "1/8 1/4 1/4 1/8 0 0",
    "0 4/7 -1/7 4/7 0 0",
    "7/90 16/45 2/15 16/45 7/90 0",
)])
V=lambda f:Matrix([f.subs({x:a,h:b}) for a,b in zip(C,H)])
check=lambda f:Poly(cancel(f),x,h).is_zero
J=lambda f:sum(a*x**(k+1)/(k+1) for (k,),a in Poly(f,x).terms())
assert A*V(x**0)==V(x) and A*V(x)==V(x*x/2)
assert A*V(x*x)-V(x**3/3)==Matrix(H)
live=[1,2,3,4]
interp=lambda u:interpolate([(C[i],u[i]/H[i]) for i in live],x)
L=interpolate([(C[i],H[i]) for i in live],x)
assert check(L+(90*x**3-170*x*x+96*x-15)/84)
D=prod((x-C[i]) for i in live)
assert Poly(D,x).degree()==4 and len(set(C[i] for i in live))==4
print("Literal normalized six rows, true C(2), four inherited live dirty clocks, and exact rank-four height cubic verified.")

ins=[x**j for j in range(5)]+[h,x*h]
out=[x,x*x/2,x**3/3+h,x**4/4+Q(3,2)*x*h,
    x**5/5+h*(3*x*x-x+Q(7,40)),
    -h*(14*x-5)/12,-h*(8*x*x-1)/16]
F=Matrix.hstack(*(V(p) for p in ins))
assert A*F==Matrix.hstack(*(V(p) for p in out))
assert F.rank()==6
q=Matrix([0,Q(1,6),-1,Q(5,3),Q(-5,6),-1,1])
assert F*q==Matrix.zeros(6,1)
inp=lambda v:sum(a*b for a,b in zip(v,ins))
act=lambda v:sum(a*b for a,b in zip(v,out))
d0=(x-1)*(2*x-1)*(4*x-3)*(4*x-1)
assert check(inp(q).subs(h,L)+5*d0/84)

tests=[
    (x**5,x**6/6,Q(1,13440)*(1508*x*x-2460*x+975)),
    (x*x*h,O,Q(1,1792)*(36*x*x-92*x+55)),
]
for f,p,quot in tests:
    vv=V(f)
    v,free=F.gauss_jordan_solve(vv)
    v=v.subs({t:0 for t in free})
    assert F*v==vv
    target=interp(A*vv-V(p))
    rhs=(act(v)-p-h*target).subs(h,L)
    numerator=rhs*inp(q).subs(h,L)+(f-inp(v)).subs(h,L)*act(q).subs(h,L)
    assert check(numerator-d0*quot*inp(q).subs(h,L))
assert Poly(tests[0][2],x).gcd(Poly(tests[1][2],x)).degree()==0
assert all(D.subs(x,C[i])==0 and H[i]!=0 for i in live)
assert L.subs(x,0)!=0
print("Dirty seventh: exact noncollision low pivot, two certified actual rank-four residuals with coprime quotients, and same-(clock,height) collisions excluded by decoder rank.")

ix=[0,1,2,3,5]
p=[prod(x-C[i] for i in ix)]
qv=[O,x-1,x*x-1]
p.extend(interpolate([(C[i],-H[i]*q.subs(x,C[i])) for i in ix],x) for q in qv[1:])
assert all(V(a+h*b)==Matrix.zeros(6,1) for a,b in zip(p,qv))
T=x*x*(x-1)**2
K=[cancel(J(a)/T) for a in p]
assert K==[(32*x*x-32*x+9)/192,-(2*x-1)/12,-(96*x-47)/384]
assert Matrix([[Poly(a,x).nth(i) for a in K] for i in range(3)]).det()!=0
for a in p:
    assert check(J(a).diff(x)-a)
print("Quiet seventh: actual zero-input scalar primitive tests give p and p' independent at every x outside {0,1}; at 0 or 1 the decoder rows alias.")
