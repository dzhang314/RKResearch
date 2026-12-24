"""Exact rational exclusions for the two remaining reflection-invariant split allocations.

Run python <this file> 1 | Singular -q, and repeat with 2.
Both rational ideals have reduced standard basis {1}. Boundary
reconstruction uses only denominators nonzero for distinct clocks.
This is scoped to the repeated-middle two-nonpure inventory.
"""
import sympy as s,sys
Z,a,t,k=s.symbols('Z a t k')
mode=int(sys.argv[1]); assert mode in (1,2)
x,y=(-a,-t) if mode==1 else (-t,-a)
P=s.Poly(Z**3+k*Z,Z)
D6=s.Poly(s.diff(s.legendre(7,Z),Z),Z).monic();D5=s.Poly(s.diff(s.legendre(6,Z),Z),Z).monic()
# normalized Ubar=cU=PL(c Z-cb); reconstruct with boundary samples
def rec(r,z,m):
 S=P.eval(r)/(2*(r-z)*(r-m))
 T=P.eval(z)/(2*(z-r)*(z-m))
 c=s.cancel((T-S)/(z-r))
 cb=s.cancel(r*c-S)
 PL=(Z-r)*(Z-z)
 U=s.Poly(PL*(c*Z-cb),Z)
 gg=s.Poly(s.cancel(s.diff(PL**2*(Z-m)*(c*Z-cb),Z)/PL),Z)
 # P=Ubar/c + gg-6Ubar => c(P-gg+6Ubar)-Ubar=0
 eq=(c*(P-gg+6*U)-U).all_coeffs()
 return c,U,eq
c,U,eq=rec(-1,a,x);w,V,eq2=rec(1,t,y)
eq+=eq2
T=P*s.Poly((Z**2-a*a)*(Z**2-t*t),Z)
kap=D6.nth(4)-T.nth(5)
eq+=s.Poly(T.as_expr()-Z*D6.as_expr()+kap*D5.as_expr(),Z).all_coeffs()
B=U*V;e=B.nth(0)/D6.nth(0)
eq+=s.rem(B-e*D6,P).all_coeffs()
eq += [c*B.eval(x)-(6*c-1)*e*D6.eval(x),w*B.eval(y)-(6*w-1)*e*D6.eval(y)]
vars=a,t,k
def fmt(p):
 q=s.Poly(p,*vars)
 return '+'.join('('+str(co)+')'+''.join('*'+str(v)+'^'+str(i) for v,i in zip(vars,mon) if i) for mon,co in q.terms()) or '0'
eq=[s.cancel(q).as_numer_denom()[0] for q in eq]
print('ring R=0,(a,t,k),dp;')
print('option(redSB); ideal I='+','.join(fmt(q) for q in eq if q!=0)+';')
print('ideal J=std(I);')
print('if (size(J)!=1 || J[1]!=1) { ERROR("unit ideal not verified"); }')
print('J; quit;')
