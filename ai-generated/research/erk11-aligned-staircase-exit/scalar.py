"""Exact rational polynomial checks for all scalar endgames; no optimizer inputs."""
import sympy as s
X,w,R=s.symbols('X w R')
Y=1-X
def ell(k,f):return s.integrate(s.expand(Y**k*f),(X,0,1))/s.factorial(k)
P=(66*X**4-120*X**3+72*X**2-16*X+1)/66
assert [ell(k,X*P)for k in range(1,6)]==[s.Rational(1,13860),0,0,0,0]
p3=s.Matrix([[s.integrate(s.expand(X*Y**2*X**(i+j)),(X,0,1))for j in range(4)]for i in range(4)])
assert p3.det()>0
print('first12 monic Jacobi alias X*P4; ell1 = 1/13860 and shifts 2..5 vanish; exact weighted Gram determinant =',p3.det())
B=4-3*w
g=(4*X+w-3*w**2)*R-B*X**2*((1-3*w)*X+4*w)
h=15*B*(1+w)*(X**3-R)-20*B*w*(X*X-R)-12*B*(X**4-R)-12*(w-1)*(1-X)*R
res=48*X**2*(X-w)**2*(3*w-4)*(X-1)
assert s.expand(s.resultant(g,h,R)-res)==0
mu=-s.Rational(1,15); W=s.Rational(4,3)
h0=(1+W)*X**3/4-W*X**2/3-X**4/5-mu*(-3*X**3/4+4*X**2/3)
assert s.expand(h0+X**2*(3*X-4)**2/45)==0
print('two-null necessity, regular resultant =',s.factor(res),'; singular fourth-moment residual =',s.factor(h0))
