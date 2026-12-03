#!/usr/bin/env python3
"""Literal first-clean5 and zero old3, including the non-silent marker."""
import sympy as s
X,r=s.symbols('X r')
R=s.Rational;f=s.factor
alpha=(3-4*r)/(2*(r-1))
D=f((10*X*X-12*X+3)/4+alpha*(X-R(1,2))*(X-1))
d0=D.subs(X,0)
rho=R(1,2)-X/3
B=R(1,4)-X*X/2
T=-(X-R(1,2))*(X-R(1,4))
v=lambda c,k:[x**k for x in c]
dot=lambda a,b:sum(x*y for x,y in zip(a,b))
def rhs(x,d):
  return s.Matrix([x,x*x/2+d,x**3/3+rho.subs(X,x)*d,
      x**4/4+B.subs(X,x)*d,(x-R(1,2))*d/2,T.subs(X,x)*d])
mat=lambda c,d:s.Matrix([v(c,k) for k in range(4)]+[d,[x*y for x,y in zip(c,d)]])
w=lambda c,row,x:f(dot(v(c,4),row)-x**5/5)
z=lambda c,d,row,x:f(dot([g*g*m for g,m in zip(c,d)],row)-R(5,2)*w(c,row,x))
c=[R(0),R(1,2),R(0),R(1),R(1)]
d=[0,-R(1,8),d0,R(1,4),0]
rows=[[],[R(1,2)],[-2*d0,2*d0],[-R(1,2)-1/(4*d0),R(3,2),1/(4*d0)],
  [R(1,6)-1/(24*d0),R(2,3),1/(24*d0),R(1,6)]]
for i in range(1,5):
 assert all(f(e)==0 for e in mat(c[:i],d[:i])*s.Matrix(rows[i])-rhs(c[i],d[i]))
assert w(c[:4],rows[4],R(1))==R(1,120)
assert f(dot([g*g*m for g,m in zip(c[:4],d[:4])],rows[4]))==R(1,48)

alpha0,t,b=s.symbols('alpha0 t b')
b1=(4*t-3)/(6*t-4)
raw4d=b*b-R(3,2)*t*b
marked=-t*t*(3*b-2)+2*(2-3*t)*raw4d
assert f(marked.subs(b,b1)-3*(2*t-1)*(6*t*t-8*t+3)/(2*(3*t-2)))==0
assert s.discriminant(6*t*t-8*t+3,t)==-8 and b1.subs(t,R(1,2))==1
stand=(10*X**2-12*X+3)/4+alpha0*(X-R(1,2))*(X-1)
assert f(s.integrate(X**2*stand,(X,0,1))+alpha0/120)==0
rr=rhs(X,stand)
m3gate=lambda row:row[3]-3*row[2]/2+row[1]/2
assert f(m3gate(rr)+X*(X-1)*(2*X-1)*((4+2*alpha0)*X-(3+2*alpha0))/8)==0
assert f(D.subs(X,r)-r*(r-1)/2)==0
assert f(d0+r/(4*(r-1)))==0
assert f(alpha.subs(r,R(3,4)))==0

rs=rhs(X,D);cs=rhs(X,0)
assert f(m3gate(cs)-X**2*(X-1)**2/4)==0
row6=mat(c,d).gauss_jordan_solve(rhs(r,D.subs(X,r)))[0].applyfunc(f)
rows.append(list(row6))
c.append(r);d.append(f(D.subs(X,r)))
B3=f(s.interpolate([(c[i],f(z(c[:i],d[:i],rows[i],c[i])/d[i])) for i in [1,2,3,5]],X))
assert s.degree(s.fraction(B3)[0],X)==3
M=mat(c,d)
assert f(M.det()+r**2*(2*r-1)/128)==0
mi=M.inv()
dirty7=(mi*rs).applyfunc(f)
clean7=(mi*cs).applyfunc(f)
assert f(z(c,d,dirty7,X)-B3*D-X*(X-r)**2*(X-1)*(2*X-1)/(4*(r-1)))==0
assert f(z(c,d,clean7,X)-X**2*(X-r)*(X-1)**2/2)==0
print('zero old3, first clean5: actual raw6/clean7 repeat r; genuine nonsilent unless r=3/4')
