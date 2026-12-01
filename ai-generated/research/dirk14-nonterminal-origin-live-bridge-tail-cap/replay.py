"""Exact degree-four origin moment and actual late-height obstruction."""
from sympy import symbols,integrate,factor,cancel,Poly,sturm,Rational
T,y,z=symbols("T y z")
J=lambda p,v:integrate(p,(T,0,v))
assert cancel(J(T*(T-1)*(T-y)*(T-z),1)+(10*y*z-5*y-5*z+3)/60)==0
uy=J(T*(T-1)*(T-z),1)/(y*(y-1)*(y-z))
uz=J(T*(T-1)*(T-y),1)/(z*(z-1)*(z-y))
assert cancel(uy-(2*z-1)/(12*y*(y-1)*(y-z)))==0
assert cancel(uz+(2*y-1)/(12*z*(y-z)*(z-1)))==0
dy=y**3/6
dz=-dy*uy/uz
my=(dz-z**3/6)/(y*(y-z))
mz=z/2-y*my/z
hx=dz*mz+dy*my-y*dz/2
P=100*y**4-300*y**3+318*y*y-138*y+21
target=-y**2*(5*y-3)*(10*y*y-10*y+3)*P/(22500*(y-1)**2*(2*y-1)**6)
assert cancel(hx.subs(z,(5*y-3)/(10*y-5))-target)==0
E=sturm(P,y)
assert E==[Poly(P/100,y).as_expr(),
    4*y**3-9*y*y+Rational(159,25)*y-Rational(69,50),
    Rational(39,400)*y*y-Rational(63,400)*y+Rational(39,800),
    Rational(36,325)-Rational(1096,4225)*y,
    Rational(21801,30030400)]
sg=lambda p,minus: (1 if Poly(p,y).LC()>0 else -1)*(-1 if minus and Poly(p,y).degree()%2 else 1)
ls=[[sg(p,s)for p in E]for s in (True,False)]
assert ls==[[1,-1,1,1,1],[1,1,1,-1,1]]
def var(x):return sum(a!=b for a,b in zip(x,x[1:]))
assert [var(x)for x in ls]==[2,2]
print("Exact four-site origin support and two live marked height taps checked.")
print("Exact late-column quartic factor; rational Sturm variations at -infinity/+infinity are both two.")
