"""Exact rational ideal replay for the reflected two-clock allocation.

Run python <this file> | Singular -q. The six necessary polynomial
equations generate the unit ideal over QQ, without saturation.
The scope is t=-a, y=-x in the centered coordinate, with symmetric
split hull; it is not a general two-clock exclusion.
"""
import sympy as s
Z,a,x,b,c=s.symbols('Z a x b c')
vars=a,x,b,c
PL=(Z+1)*(Z-a);U=PL*(Z-b);V=-U.subs(Z,-Z)
g=s.cancel(s.diff(PL**2*(Z-x)*(Z-b),Z)/PL)
ps=s.Poly(U+c*(g-6*U),Z)
P=s.Poly(Z**3+ps.nth(1)*Z,Z)
D6=s.Poly(s.diff(s.legendre(7,Z),Z),Z).monic()
D5=s.Poly(s.diff(s.legendre(6,Z),Z),Z).monic()
T=P*s.Poly((Z**2-a*a)*(Z**2-x*x),Z)
k=D6.nth(4)-T.nth(5)
B=s.Poly(U*V,Z);e=B.nth(0)/D6.nth(0)
eq=[ps.nth(2),ps.nth(0)]
eq+=s.Poly(T.as_expr()-Z*D6.as_expr()+k*D5.as_expr(),Z).all_coeffs()
eq+=s.rem(s.Poly(B-e*D6,Z),P).all_coeffs()
eq+=[c*B.eval(x)-(6*c-1)*e*D6.eval(x)]
def fmt(p):
 q=s.Poly(p,*vars)
 return '+'.join('('+str(co)+')'+''.join('*'+str(v)+'^'+str(i) for v,i in zip(vars,mon) if i) for mon,co in q.terms()) or '0'
print('ring R=0,(a,x,b,c),dp;')
print('option(redSB); ideal I='+','.join(fmt(q) for q in eq if q!=0)+';')
print('ideal J=std(I);')
print('if (size(J)!=1 || J[1]!=1) { ERROR("unit ideal not verified"); }')
print('J; quit;')
