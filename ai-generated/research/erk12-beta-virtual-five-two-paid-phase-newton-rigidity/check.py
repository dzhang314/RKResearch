"""Exact symbolic checks of the algebra in the backward-five rigidity proof."""
import sympy as s

X,a,d=s.symbols('X a sigma')
q=s.Rational
T=lambda j:sum(X**i for i in range(j+1))/((j+1)*(j+2))-X**(j+1)/(j+2)
for j in range(4):
    assert s.expand(T(j)-(1-X)*sum((i+1)*X**i for i in range(j+1))/((j+1)*(j+2)))==0

W=s.symbols('W0:5')
for j in range(4):
    u=lambda j:a*W[j]-W[j+1]
    B=(j+2)*W[j+1]-((j+2)*a+j)*W[j]+(j*a*W[j-1] if j else 0)
    A=(j+3)*W[j+1]-((j+2)*a+j+1)*W[j]+(j*a*W[j-1] if j else 0)
    assert s.expand(B+(j+2)*u(j)-(j*u(j-1) if j else 0))==0
    assert s.expand(A-B-(W[j+1]-W[j]))==0

w0,w1,w2=W[:3]
E0=w0-w1-d*(2*w1-2*a*w0)
E1=w1-w2-d*(3*w2-(3*a+1)*w1+a*w0)
M=s.Matrix([[3*w1-w0,-2*w0],[4*w2-2*w1,w0-3*w1]])
v=s.Matrix([w0-w1,w1-w2])
u=s.solve([E0,E1],(w1,w2),simplify=True)
assert s.factor(M.det().subs(u)-(-12*w0*w0*d*d*(a-1)**2*(d-1)/((2*d+1)**2*(3*d+1))))==0
assert s.expand(E0.subs(d,-q(1,2))-w0*(1-a))==0
U={w0:0,w2:(3*a-1)*w1}
assert s.factor(E1.subs(d,-q(1,2)).subs(U))==0
assert s.factor(M.det().subs(U))==-9*w1*w1
assert s.factor(E0.subs(d,-q(1,3)).subs(w1,(3-2*a)*w0))==0
assert s.factor(E1.subs(d,-q(1,3)).subs(w1,(3-2*a)*w0)-2*(a-1)**2*w0)==0
U={w1:(1+2*a)*w0/3,w2:(3*a*a+2*a+1)*w0/6}
assert all(s.factor(z)==0 for z in (M*s.Matrix([1,a])).subs(U))
assert s.factor((v[1]-a*v[0]).subs(U)-w0*(a-1)**2/6)==0
U={w1:w0,w2:w0}
assert all(s.factor(z)==0 for z in s.Matrix([E0,E1]).subs(d,0).subs(U))
assert M.subs(U)[0,:]==s.Matrix([[2*w0,-2*w0]])

# Check the divided-difference deletion law on symbolic samples.
for k in (2,3,4):
    scales=s.symbols('c:'+str(k+1)); vals=s.symbols('f:'+str(k+1))
    from math import prod
    def DD(f,m):
        return sum(f[i]/prod(scales[i]-scales[j]for j in range(m)if j!=i)for i in range(m))
    assert s.cancel(DD([(scales[-1]-x)*f for x,f in zip(scales,vals,strict=True)],k+1)+DD(vals,k))==0

# The two putative ratio identities really are nonzero quartic constraints.
zeta,x=q(51,100),q(3,20)
J=X**4-2*X**3+q(14,11)*X**2-q(3,11)*X+q(1,66)
D=(X-zeta)*(1-X)*(X-x)
kap,t=s.symbols('kappa rt')
assert J.subs(X,zeta)!=0
assert s.Poly(kap*J-t*D,X).degree()==4
assert s.Poly(kap*J+T(0)*D,X).degree()==4
assert s.factor((kap*J+T(0)*D).subs(X,zeta)/kap)==J.subs(X,zeta)

print('Exact determinant, four exceptional transfers, divided-difference signs and both nonzero quartic guards checked.')
