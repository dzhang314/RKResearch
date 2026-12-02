"""Exact after-both real rankdrop elimination from original early probes."""
from math import prod
from sympy import QQ, factor
from sympy.polys.fields import field
F,t,g,x=field('t g x',QQ)
O=F(1)
D=(g*t-1)**2+2*g*(t-1)**2
w=(g*t-1)*(g*t*t-1)/D
U=g*g*t*t+8*g*t*t-18*g*t+8*g+1
b=(1/g-1)/(t-1); a=1-b
H=lambda y:a*y*y/2+b*y**3/3
P2=lambda f,y:f(O)*y*(y-t)/(1-t)+g*f(t)*y*(y-1)/(t*(t-1))
assert H(w)/w**2==(g*t-1)*U/(6*g*(t-1)*D)
assert P2(H,w)/w==(g*t-1)*(g*t+1)/(6*g*(t-1))
w0=w.as_expr().subs(g.as_expr(),-1/t.as_expr())
assert factor(U.as_expr().subs(g.as_expr(),-1/t.as_expr())+4*(2*t.as_expr()-1)*(t.as_expr()-2)/t.as_expr())==0
assert w0.subs(t.as_expr(),2)==2 and w0.subs(t.as_expr(),QQ(1,2))==1
qw=P2(H,w)/H(w)
assert 1/qw==(g*t-1)*(g*t*t-1)*U/((g*t+1)*D**2)
print("Original H and P_H exceptional zero at Γt+1=0 forces w=t or w=1 exactly")
n=[O,t,w]; q=[O,g,qw]
sep=lambda i:prod((n[i]-u for j,u in enumerate(n) if j!=i),start=O)
P3=lambda f,y:sum(q[i]*f(v)*y*prod((y-u for j,u in enumerate(n)if j!=i),start=O)/(v*sep(i))for i,v in enumerate(n))
V=lambda i,y: y**4/4-sum(v for j,v in enumerate(n)if j!=i)*y**3/3+prod((v for j,v in enumerate(n)if j!=i),start=O)*y*y/2
P=lambda y:sum(V(i,y)/(q[i]*sep(i))for i in range(3))
L=lambda y:sum(n[i]*V(i,y)/(q[i]*sep(i))for i in range(3))
K=lambda y:(1+t+w)*y**4/4-(t+w+t*w)*y**3/3+t*w*y*y/2-y**5/5
C=x**3*(x-1)*(x-t)*(x-w)
N=g**3*t**4+g*g*(17*t**4-51*t**3+46*t*t-15*t)+g*(15*t**3-46*t*t+51*t-17)-1
assert P(x)*P3(K,x)-K(x)*P2(P,x)==C*D*(x-w)*N/(60*g*(t-1)**3*(g*t+1)*U)
assert P(x)*P3(L,x)-L(x)*P2(P,x)==C*(g-1)*(g*t-1)*D*(x-w)/(4*g*(t-1)**2*(g*t+1)*U)
v=t.as_expr()
assert factor(N.as_expr().subs(g.as_expr(),1)-18*(v-1)**3*(v+1))==0
assert factor(w.as_expr().subs(g.as_expr(),1)-(v+1)/3)==0
print("Original fourth-nonzero pure Y^4 and actual Y²R fifth crosses factored exactly")
print("Only Γ=1 remains from the second; first then t=-1 sends w=0")
