"""Exact fifth marked-pair determinant over Q(s,p,C)[X]."""
import sympy as S
from sympy.polys.fields import field
from sympy.polys.rings import ring

K,s,p,c=field("s,p,c",S.QQ)
R,x=ring("X",K)
d=2*c*p/(6*p-c*s)
hc=c*(s*c-4*p)/(2*(4*c-3*s))
hd=2*c*p*p*(-2*c*s+9*p)*(-c*s+4*p)/(
    (-c*s+6*p)**2*(-4*c*p-c*s*s+7*p*s))
E=x*x-s*x+p
M3=(x-c)*E
M4=(x-d)*M3
H2=x*x/2-2*c*E/(4*c-3*s)
z=(hd-H2(d))/M3(d)
H3=H2+z*M3
k=-2*(c*c-2*c*s+6*p)/(3*(-c*s+4*p))
l=-2*(-c*s+3*p)/(3*(-c*s+4*p))
ts=[R.zero,R.one,4*x/3,3*x*x/2+k*E]
r0=x
r1=x*x+l*E


def J(f):
    return R.from_dict({(i+1,):v/(i+1)for (i,),v in f.items()})


def T(f):
    return sum((f.get((i,),K.zero)*v for i,v in enumerate(ts)),R.zero)


def scalar_at(f,t,hh,hull):
    rem=f%hull
    return (J(rem)+hh*T(rem))(t)


def line(t,u,v,w):
    return u+(x-t)*(w-u)/(v-t)


td=[(scalar_at(x**4,t,h,m)-t**5/5)/h for t,h,m in ((c,hc,M3),(d,hd,M4))]
rd=[scalar_at(x*x*H,t,h,m)/h for t,h,m,H in ((c,hc,M3,H2),(d,hd,M4,H3))]
ts.append(8*x**3/5+E*line(c,(td[0]-8*c**3/5)/E(c),d,(td[1]-8*d**3/5)/E(d)))
r2=x**3+E*line(c,(rd[0]-c**3)/E(c),d,(rd[1]-d**3)/E(d))
V0=r0-T(H3)
V1=r1-T(x*H3)
quo,rem=divmod(x*x*H3,M4)
V2=r2-T(rem)
U1=V1-x*V0
W1=J(x*H3)-x*J(H3)
U2=V2-x*x*V0-quo*T(M4)
W2=J(rem)-x*x*J(H3)+quo*J(M4)
pair=W1*U2-W2*U1
factor=s*(-c*s+6*p)**3/(60*(-4*c+3*s)*(-2*c*s+9*p)*
                          (-c*s+4*p)*(-4*c*p-c*s*s+7*p*s))
assert pair == factor*x*x*(x-d)**2*M4
assert not W1.get((0,),K.zero) and not W2.get((0,),K.zero)
print("Exact fifth marked determinant:", S.factor(factor.as_expr()), "* X^2 (X-D)^2 M4.")
print("Origin coefficients U1(0), U2(0):", S.factor(U1.get((0,),K.zero).as_expr()), S.factor(U2.get((0,),K.zero).as_expr()))
F1=28*c*c*s-108*c*p-5*c*s*s+15*p*s
F2=(9*s-c)*p-2*c*s*s
D0=15*(-4*c+3*s)*(-2*c*s+9*p)*(-c*s+4*p)*(-4*c*p-c*s*s+7*p*s)
assert U1.get((0,),K.zero)==c*c*p*p*s*F1/D0
assert U2.get((0,),K.zero)==-8*c**3*p*p*s*F2/D0
assert (9*s-c)*F1-(-108*c+15*s)*F2==-c*s*(4*c-3*s)*(7*c-5*s)
assert (-4*c*p-c*s*s+7*p*s).as_expr().subs(
    {next(v for v in K.symbols if str(v)=="c"):5*K.symbols[0]/7,
     next(v for v in K.symbols if str(v)=="p"):5*K.symbols[0]**2/29}
).expand()==0
print("Under live early guards the origin forces h=0; the simultaneous-origin pole is excluded.")
