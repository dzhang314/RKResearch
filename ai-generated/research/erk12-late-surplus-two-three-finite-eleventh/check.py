import sympy as s
Y,t,e,a,b,k,omega,w,S,T,gamma=s.symbols('Y t e a b k omega w S T gamma',nonzero=True)
B=omega+T*S/w;BW=T*S;g=S;gW=w*S
assert s.cancel((gW-w*g)-gamma*(BW-w*B)-gamma*w*omega)==0
# Actual fifth charge is zero through 10. U_E is zero through 9.
x,y,z,ue,v,h,j,i,d,r=s.symbols('x y z ue v h j i d r')
A=s.Matrix([[0,0,0],[h,0,0],[j,i,0]])
C=s.diag(x,y,z); R=A*A+A*C-C*A
q=s.Matrix([0,v,d]);u=s.Matrix([ue,d,r])
assert all(s.expand(c)==0 for c in (R*q)-s.Matrix([0,0,i*v*(y-z)]))
assert s.expand((R*u)[1]-h*(x-y)*ue)==0
# If Rq and Ru lie in a line, their minor in coordinates 11,12 vanishes.
m=s.factor(s.Matrix.hstack(R*q,R*u)[1:,:].det())
assert s.cancel(m+h*i*v*ue*(x-y)*(y-z))==0
print('shared clean residual = gamma*w*omega; one-line commutator minor = -A11,10*(x-y)*E(x)*A12,11*g11*(y-z)')
N=Y* (Y-2)*(Y-a)*(Y-b)*(Y-e)*(3*Y**2+4*Y+7)
assert s.div(N,Y*(Y-2)*(Y-a)*(Y-b)*(Y-e),Y)==(3*Y**2+4*Y+7,0)
assert 10-5-4==1 and s.degree(s.expand((Y-x)*(Y-y)),Y)==2
P=s.Poly(Y**2*(k+Y),Y);psi=a+b*Y;wn=-2*Y*(-1+Y**5)
assert s.expand((Y-e)*P.as_expr()+psi*wn).coeff(Y,1)==2*a
print('five early clean roots leave degree at most two; the shared root adds at most one separate clock')
