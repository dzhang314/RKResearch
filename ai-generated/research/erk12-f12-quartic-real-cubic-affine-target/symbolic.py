"""Original triangular high coefficients, and a rational one-parameter quartic subfamily."""
from sympy import Poly, Rational as Q, expand, factor, symbols
R,G,S=symbols("R G S")
a=(R-Q(5,2))/20;b=Q(1,4);C=Q(-1,20)
j=[Q(v)for v in ("1/132","-5/33","10/11","-25/11","5/2","-1")]
k=lambda i:R*(Q(1,i+2)-b)+a
ll=lambda i:b-Q(1,i+2)
u0=C*j[0]/G;u1=(C*j[1]-k(0)*u0)/G;u2=(C*j[2]-k(1)*u1-ll(0)*u0)/G
U=[u0,u1,u2,1]
def vx(A):return sum(v*S**i for i,v in enumerate(A))
W=vx(U);D=vx([0]+[v/(i+2)for i,v in enumerate(U)])
Q4=(D-(a+b*S)*W)/C
w=(G+R*a)/C
g=G+k(2)*u2+ll(1)*u1-C*j[3]
assert expand(k(3)+ll(2)*u2-C*j[4])==0
assert expand(C*((R-S)*Q4+w*W-vx(j))-g*S**3)==0
Pol=506880000*G**4-57600000*G**3-1152000*G**2*R+2560000*G**2-25600*G*R**2+80800*G*R-52000*G-384*R**3+1480*R**2-1450*R+375
assert factor(Pol-g*G**3*506880000)==0
assert Poly(Pol.subs(R,Q(3,5)),G).count_roots(Q(".05797454"),Q(".05797455"))==1
print("degree-three contact yields exact quartic at beta=1/4; degree-four contact already paid")
print("four-variable triangular specialization and original polynomial identity exactly checked")
