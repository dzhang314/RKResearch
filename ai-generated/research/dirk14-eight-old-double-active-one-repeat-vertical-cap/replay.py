"""Exact scalar eliminants and Simpson calibration in the pure-vertical frame."""
from sympy import symbols,Rational as Q,integrate,cancel,expand
t,y,h=symbols("t y h")
J=lambda p,v:integrate(p,(t,0,v))
assert J(t*(t-1)*(t-2),1)==Q(1,4)
card=t*(t-2)*(t-y)/(y-1)
pu=J(card,y)
C=t*(t-1)*(t-2)*(t-y)
assert cancel(-J(C,y)-pu/5-y**3*(y-2)**3/(20*(y-1)))==0
assert (Q(4,3)+Q(16,3)-Q(32,5))/Q(4,3)==Q(1,5)
print("Exact Simpson first-normal calibration and no separated second normal with pooled-zero T.")

C=t*(t-1)
k=[1/(6*h),1/(12*h),1/(20*h)]
j=[J(t**i*C,y)for i in range(3)]
d=(j[2]-y*j[1])*(k[1]-y*k[0])-(k[2]-y*k[1])*(j[1]-y*j[0])
assert cancel(d-y**3*(y-1)**3/(120*h))==0
C=t*(t-1)*(t-y)
d=J(C,1)*J(t*C,y)-J(t*C,1)*J(C,y)
assert expand(d+y**3*(y-1)**3/120)==0
print("Both diffuse-T cases end in exact scalar determinants with collision roots only.")
