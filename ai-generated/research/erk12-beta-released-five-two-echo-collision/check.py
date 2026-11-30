"""Independent symbolic arithmetic for the literal two-echo collision."""
import sympy as s
Q=s.Rational
x,d,u,h,a,b,t,l,r,g,k,SJ,A=s.symbols('x d u h a b t lam rho gamma k2 SJ A')
P3=s.prod(x-v for v in (a,b,t))
P4=(x-h)*P3;P5=(x-u)*P4
k0,k1=s.symbols('k0 k1')
K=k0+k1*x+k*x*x
G=K+g*P3+r*P4
B1=(1+2*x)/3
B2=(1+2*x+3*x*x)/6
c=lambda expr,n:s.expand(expr).coeff(x,n)
L=-g/2-r*(Q(1,3)+(u+x)/2)
assert c(-B1*G+2*r*P5/3,4)==s.expand(-2*g/3-r*B1.subs(x,u))
assert c(-B1*G+2*r*P5/3,5)==0
assert c(-B2*G-P5*L,5)==c(-B2*G-P5*L,6)==0
assert c(G,3)==s.expand(g-r*(h+a+b+t))
assert s.expand(c(G,3)-r*SJ+r*(u+h+a+b+t))==s.expand(g+r*(u-SJ))
D1=A*(1-B1.subs(x,d))-r
D2=A*(1-B2.subs(x,d))-g-r*(1+u)
C=g/4+r*(Q(1,6)+(u+d)/4)
cad=(r*D2/3-C*D1).subs({A:r*(1+2*l)/(2*l*(1-u)),g:r*(1-u)/(1+3*l)})
assert not s.cancel(cad-l*r*r*(d-u)/(4*(1+3*l)))
zz=s.factor(cad.subs(l,-Q(1,2)))
assert not s.expand(zz-r*r*(d-u)/4)
# The lambda=-1/3 branch is general, not a numerical fixture: the three
# low moments are identical at the next donor after dividing X-1.
cs=list(map(Q,['2/11','3/7','9/13']))
J=s.prod(x-v for v in cs);JJ=s.diff(J,x)
weights=[1/JJ.subs(x,v)for v in cs]
assert [sum(v**j*w for v,w in zip(cs,weights,strict=True))for j in range(3)]==[0,0,1]
assert [sum(v**j*w/(1-v)for v,w in zip(cs,weights,strict=True))for j in range(3)]==[1/J.subs(x,1)]*3
print('Exact polynomial decomposition, donor amplitude cross-product, zero pivot, and degree-three barycentric identities pass.')
