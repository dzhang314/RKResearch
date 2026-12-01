"""Small exact scalar blocks of the two-independent-repeat placement ledger."""
from sympy import symbols,Rational as Q,Poly,QQ,integrate,invert,cancel,expand
t,u,y,h,p=symbols("t u y h p")
J=lambda a:integrate(a.subs(t,u),(u,0,t))
C=t*(t-1)
Jc=[J(t**j*C).subs(t,y) for j in range(3)]
k=[y/(6*h),y/(12*h),y/(20*h)]
b0,b1=Jc[1]-y*Jc[0],k[1]-y*k[0]
a0,a1=Jc[2]-y*Jc[1],k[2]-y*k[1]
assert cancel(a0*b1-a1*b0-y**4*(y-1)**3/(120*h))==0
C2=t*(t-1)*(t-y)
a,b=J(C2),J(t*C2)
assert expand(a.subs(t,1)*b.subs(t,y)-b.subs(t,1)*a.subs(t,y)+y**3*(y-1)**3/120)==0
print("Exact one- and two-contact repeated-origin determinants have only collisions.")

H=t*(1-5*t+5*t*t)
F=p+(t-1)/3
R=p+(t-1)/5
k=Q(35,12)
C=cancel((J(H)+H*F)/k)
C3=cancel(C/t)
q=(F*R-t*(t-1)/15)/k
b=Q(3,2)*(F*F-k*q)
K1=(q*(F-R)+q.diff(t)*b)*Q(5,6)
Cs=(t-1)*C
qs=cancel((t-1)*q+K1)
assert cancel(qs.subs(t,0)+2*(3*p-1)*(36*p-7)/525)==0
A=QQ.frac_field(p)
L=Poly(C3,t,domain=A); den=Poly(H*t*(t-1),t,domain=A)
iv=invert(den,L)
assert (den*iv).rem(L).as_expr()==1
guard=(3*p-1)*(12*p+1)
for a in iv.all_coeffs():
    assert cancel(guard**2/a.as_numer_denom()[1]).is_polynomial(p)
assert cancel(C3.subs(t,0)-4*(3*p-1)/35)==0
assert cancel(C3.subs(t,1)-(12*p+1)/35)==0
for j,expected in [(0,(36*p-7)/30),(1,-(84*p-13)/210)]:
    f=J(t**j*Cs)
    assert cancel(f.subs(t,1))==0
    z=(Poly(f,t,domain=A)*iv).rem(L).nth(2)
    assert cancel(z-expected)==0
assert (-(84*p-13)/210).subs(p,Q(7,36))==-Q(1,63)
print("Exact fourth-contact polar return: scalar root p=7/36, unavoidable true masked D6 residue −1/63.")
