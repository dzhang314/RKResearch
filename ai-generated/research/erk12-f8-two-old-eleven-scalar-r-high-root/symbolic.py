from sympy import symbols,Rational,Poly,cancel,factor,prod,Matrix
p,u,x=symbols('p u x')
s=Rational(1,2);tau=1/p
D=x*(x-1)
Z=D*(x-s)*(x-u)
K=3*(1-p*s)
H=-(1-p*x)*x**2*(x-1)/(4*K)-p*Z/(4*K)-x*(x-s)*(x-u)/(24*(1-s)*(1-u))
v=[-24*(1-p),96*(1-p*s),-4*K/(u*u*(u-1))]
Y=[1,s,u]
E=prod(x-a for a in Y)
d=[prod(y-z for z in Y if z!=y)for y in Y]
basis=[Z,D*D,H]
L=[Poly(q,x).integrate()for q in basis]
S=[];C=[]
for q,J in zip(basis,L):
    S.append(Poly(sum(g*J.eval(y)*prod(x-b for b in Y if b!=y)/den for g,y,den in zip(v,Y,d)),x))
    C.append(cancel(sum(g*J.eval(y)/((tau-y)*den)for g,y,den in zip(v,Y,d))+Poly(q,x).nth(3)*K/((tau-s)*(tau-u))))
print('C0',*[factor(a)for a in C],flush=True)
a,b,c=L
d,e,f=S
R=a*(e*C[2]-f*C[1])-b*(d*C[2]-f*C[0])+c*(d*C[1]-e*C[0])
R,rem=divmod(R,Poly(x*x*E,x))
assert all(cancel(a)==0 for a in rem.all_coeffs())
print('degree after division',R.degree())
for k in range(3):print('k',k,factor(R.nth(k)),flush=True)
# Monic ratios are convenient for exact low elimination.
fDr=Poly(R.as_expr(),x)
for k in (0,1):print('scale',k,factor(cancel(fDr.nth(k)/fDr.nth(2))),flush=True)

# The early coefficient row C0 cannot vanish identically on the guarded chart.
from sympy import gcd, fraction
guard0=36*p*u**2-80*p*u+45*p+24*u**2-36*u+10
guard1=24*p*u**2-40*p*u+15*p+6*u**2-24*u+20
assert cancel(C[0]-p*guard0/(10*(u-1)**2*(p*u-1)))==0
assert cancel(C[1]-2*p*guard1/(5*(u-1)**2*(p*u-1)))==0
assert cancel(C[2]-p*(2*p*u-p-2)/(2*(u-1)*(p*u-1)))==0
num=[fraction(cancel(c.subs(p,2/(2*u-1))))[0]for c in [guard0,guard1]]
assert Poly(gcd(*num),u).monic().as_expr()==u-1
print("C0 has no guarded zero: numerator gcd after the third equation is u-1")
