"""Rational-polynomial ninth old compatibility, with cubic Jacobi reduction."""
from sympy import symbols,Rational as Q,Poly,prod,cancel
r,x=symbols('r x')
pts=[Q(0),Q(1,4),Q(1,2),Q(3,4),Q(1),-Q(1),r]
h=[Q(0),Q(1,384),-Q(1,48),Q(1,128),Q(0),-(r+1)*(3*r+5)/(6*(3*r-2)*(16*r-5)),Q(0)]
cards=[prod((x-t)/(s-t)for j,t in enumerate(pts)if i!=j)for i,s in enumerate(pts)]
f=lambda j:cancel(-sum(h0*(t**j-1)*L for t,h0,L in zip(pts,h,cards)))
p,q=f(1),f(2)
J=lambda p:sum(v*x**(j[0]+1)/(j[0]+1)for j,v in Poly(p,x).terms())
N=[14*r*(64*r**3-127*r**2+78*r-14),
    -7*(64*r**4-345*r**3+245*r**2+r-14),
    -42*(96*r**4-14*r**3-34*r**2-15*r+7),
    7*(832*r**4+228*r**3-577*r**2-117*r+69),
    -2*(1120*r**4+2848*r**3-2092*r**2-871*r+336),
    576*(r+1)*(5*r**2-5*r+1),-192*(5*r**2-5*r+1)]
S=sum(c*x**i for i,c in enumerate(N))
D=3024*(2*r-1)*(3*r-2)*(4*r-3)*(4*r-1)*(16*r-5)
assert cancel(p*J(q)-q*J(p)-x**4*(x-1)*(x-r)*S/D)==0
C=list(map(Q,("4/429","-24/143","150/143","-40/13","60/13","-24/7","1")))
assert all(sum(c/(j+i+3)for j,c in enumerate(C))==0 for i in range(6))
print("exact moving sixth-degree ninth-row compatibility and monic X^2 Jacobi polynomial")
