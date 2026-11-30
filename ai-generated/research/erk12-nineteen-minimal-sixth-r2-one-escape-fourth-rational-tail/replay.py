"""Exact minimal-sixth fourth-rational tail identities (SymPy)."""

import sympy as s

a, r, l, m, g, u, w = s.symbols("a r lam m gamma alpha omega")
reg = ((r*u-w)*(m+1-l)*(m+2-l)
       + a*(r*(g*m+1)-u*m)*(m+2-l)
       - a**2*m*(g*(m+1)+1))
assert s.degree(reg,m) == 2
assert s.factor(reg.subs(m,l-2)) == -a**2*(l-2)*(g*l-g+1)
reg = s.cancel(reg.subs(g,1/(1-l)))
assert s.cancel(reg.subs(m,l-1) + a*(l-1)*(u+a/(1-l))) == 0
assert s.cancel(reg.subs(u,-a/(1-l))+w*(l-m-2)*(l-m-1)) == 0
sing1 = ((r*u-w)+a*(r*(g+1/m)-u)-a**2*(g+1/(m+1)))*m*(m+1)
assert s.cancel(sing1).subs(m,-1)==a**2
n,x,y1,B1=s.symbols("n X y1 B1")
sing2=(r*u-w)*n + (r*g-u)*(n+1)*a + r*a - a*a*(g*(n+2)+1)
alpha=(r-2*a)*g+r-a
omega=(r-a)**2*(g+1)
assert s.expand(sing2.subs({u:alpha,w:omega})) == 0
assert s.expand(omega+(x-r)*(alpha+g*x)-(-a+x)*(-a*g-a+g*x+r)) == 0
D=[B1*(a**j/(r-a)**2 + (j*a**(j-1)/(r-a) if j else 0)) for j in range(6)]
B=[j*B1*a**(j-1) if j else 0 for j in range(5)]
assert all(s.cancel(D[j+1]-r*D[j]+B[j])==0 for j in range(5))
assert s.cancel(D[1]-y1*D[0]-B1*(r-y1)/(r-a)**2)==0

d,z=s.symbols("d z")
Delta=lambda z: 10*z*z-8*z+1
C=[d]
for j in range(4):
    C.append(r*C[-1]+s.Rational(1,(j+1)*(j+2)))
T=[C[j+1]-z*C[j] for j in range(4)]
E=s.Matrix([[C[j],C[j+1],C[j+2],C[j+1]/(j+1)] for j in range(3)]
           +[[1,z,z*z,0]]).det()
H=s.Matrix([[T[j+1],-T[j],T[j+1]/(j+1)] for j in range(3)]).det()
assert s.cancel(-12960*H/(r-z)-12960*E+3*(z-1)*(3*d*Delta(r)+15*r-7))==0
assert Delta(s.Rational(7,15)) != 0
assert s.cancel(E.subs(d,(7-15*r)/(3*Delta(r)))+Delta(z)/(6480*Delta(r)**2))==0
assert all(s.integrate((1-x)*x**j*Delta(x),(x,0,1))==0 for j in (0,1))
assert s.cancel(sum(co*C[i] for i,co in enumerate([1,-8,10]))
                - (Delta(r)*d+5*r-s.Rational(7,3)))==0
print("regular/singular reverse contact, fourth/third determinants, Gaussian moments: exact checks passed")
