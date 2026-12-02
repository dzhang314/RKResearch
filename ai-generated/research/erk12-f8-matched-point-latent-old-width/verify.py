"""Exact finite-pairing completion with a latent old read, and true two-ear cross."""
from sympy import Matrix, Poly, QQ, Symbol, expand, factor, integrate, prod, symbols
T=Symbol("T")
w=T*(1-T)
I=lambda p:integrate(expand(p),(T,0,1))
nodes=[QQ(i,10)for i in range(11)]
ts=nodes[:-1]
D=[prod(t-u for u in ts if u!=t)for t in ts]
mu=[I(prod(T-u for u in nodes if u!=t))/prod(t-u for u in nodes if u!=t)for t in nodes]
assert all(mu)
assert all(sum(b*t**k for t,b in zip(nodes,mu))==QQ(1,k+1)for k in range(12))
p=M=Matrix([[sum(t**(j+k)/e for t,e in zip(ts,D))for k in range(6,10)]for j in range(4)])
assert p.det()
a=QQ(2,7);g=QQ(3,11)
oldvalues=[QQ(t) for t in (2,-1,5,3)]
p0=sum(c*T**j for j,c in zip(range(6,10),p.inv()*Matrix([-b for b in oldvalues])))
assert Poly(p0,T).degree()==9
assert all(sum(p0.subs(T,t)*t**j/e for t,e in zip(ts,D))==-oldvalues[j]for j in range(4))
gram=Matrix([[I(w*T**(j+k))for k in range(5)]for j in range(5)])
r=Matrix([sum(b*(1-t)*t**j*p0.subs(T,t)for t,b in zip(nodes,mu))-g*a**j for j in range(1,6)])
K=sum(v*T**j for j,v in enumerate(gram.inv()*r))
assert all(I(w*T**j*K)==r[j]for j in range(5)) and Poly(K,T).degree()<=4
print("Latent old value: actual four-polynomial moment system with arbitrary raw traces and exact adjusted Gram representative")

u,z,s,t=symbols("u z s t")
A=1+2*z/u
B=1+2*z
C=1+2*z*u
# Use the original first truth relation B/A=2s/3 before dropping B.
def fac(f):return factor(f)
b_s=s*s/(2*A)
ff=-u*B/4
assert fac(ff*b_s)==fac(-u*u*s*s*(2*z+1)/(8*(u+2*z)))
b_t=(s*t*t/2-t**3/3)/(A*s/3)
v=(t*t/2-A*b_t)/s
assert fac(A*b_t+s*v-t*t/2)==0
assert fac(2*s*A*b_t/3+s*s*v-t**3/3)==0
G=C*b_t+s**3*v-t**4/4
quot=(C-A*s*s/2)/ff
assert fac(G-quot*ff*b_t+t*t*(t-s)**2/4)==0
print("Dirty later-old rank-two cross:",fac(G-quot*ff*b_t))
