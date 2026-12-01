"""True six-row scalar/marked reverse head with an actual independent D5 axis."""
from sympy import Matrix, Poly, QQ, Rational as Q, cancel, expand, integrate, interpolate, sqrt, symbols

t,h= symbols("t h")
O,I=Q(0),Q(1)
X=[O,I,Q(2),Q(3),Q(3,2)]
A=[[O,O,O,O,O],
   [Q(1,2),Q(1,2),O,O,O],
   [Q(1,2),I,Q(1,2),O,O],
   [Q(3,2),O,O,Q(3,2),O],
   [Q(63,128),Q(567,640),Q(81,640),-Q(3,640),O]]
H=list(Matrix(A)*Matrix([x*x for x in X])-Matrix([x**3/3 for x in X]))
assert H==[O,Q(1,6),Q(1,3),Q(9,2),Q(9,40)]
v=Q(4)
T3=3*t/2
T4=6*t*t/5+12*t/5-Q(9,5)
R0=t/2
R1=t*t-2*t+Q(3,2)
K=lambda p:Poly(p,t).nth(2)+Poly(p,t).nth(3)*T3+Poly(p,t).nth(4)*T4
J=lambda p,x:integrate(p,(t,0,x))
L=interpolate(list(zip(X,H)),t)
W=interpolate(list(zip(X,[x*y for x,y in zip(X,H)])),t)
delta0=h-L.subs(t,v)
delta1=v*h-W.subs(t,v)
e0=J(L,v)+h*(K(L).subs(t,v)-R0.subs(t,v))
e1=J(W,v)+h*(K(W).subs(t,v)-R1.subs(t,v))
res=expand(e1*delta0-e0*delta1)
lo=Q(133,15)-3*sqrt(241)/5
F=QQ.algebraic_field(sqrt(241))
put=F.from_sympy
assert put(res.subs(h,lo))==F.zero and put(delta0.subs(h,lo))!=F.zero
assert 15**2<241<16**2
print("Exact selected h=133/15−3√241/5 with live self denominator and both original marked equations.")

self=-put(e0.subs(h,lo))/put(delta0.subs(h,lo))
assert self!=F.zero
cards=[interpolate([(x,Q(int(i==j))) for j,x in enumerate(X)],t) for i in range(5)]
row=[put(J(p,v))+put(lo)*put(K(p).subs(t,v))-self*put(p.subs(t,v)) for p in cards]+[self]
A=[[put(a) for a in arow]+[F.zero] for arow in A]+[row]
X=list(map(put,X+[v]))
H=list(map(put,H+[lo]))
def read(inp):
    return [sum((c*x for c,x in zip(row,inp)),F.zero) for row in A]
def ev(p,x):
    ans=F.zero
    for c in reversed(p):ans=ans*x+c
    return ans
def vec(p):
    d=Poly(p,t)
    if d.is_zero:return [F.zero]
    return [put(d.nth(j)) for j in range(d.degree()+1)]
for j,flag in enumerate([0,0,1,T3,T4]):
    assert read([x**j for x in X])==[x**(j+1)/(j+1)+a*ev(vec(flag),x) for x,a in zip(X,H)]
for j,flag in enumerate([R0,R1]):
    assert read([x**j*a for x,a in zip(X,H)])==[a*ev(vec(flag),x) for x,a in zip(X,H)]

D5=[p-x**6/6 for p,x in zip(read([x**5 for x in X]),X)]
out2=read([x*x*a for x,a in zip(X,H)])
T5=interpolate([(F.to_sympy(X[i]),F.to_sympy(D5[i]/H[i]))for i in range(1,5)],t)
R2=interpolate([(F.to_sympy(X[i]),F.to_sympy(out2[i]/H[i]))for i in range(1,5)],t)
U=[v-a*ev(vec(T5),x) for v,a,x in zip(D5,H,X)]
V=[v-a*ev(vec(R2),x) for v,a,x in zip(out2,H,X)]
assert U[:5]==[F.zero]*5 and V[:5]==[F.zero]*5
assert U[5]!=F.zero and V[5]!=F.zero
mu=V[5]/U[5]
assert all(b==mu*a for a,b in zip(U,V))
assert all(a!=F.zero for a in H[1:5])
print("All 54 actual low reads: D5=h*T5+U and Ahat(X²h)=h*R2+mu*U, with new U and mu both exactly nonzero.")
