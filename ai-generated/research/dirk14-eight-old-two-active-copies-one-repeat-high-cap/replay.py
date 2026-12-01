"""Exact all-moving common-height conservation elimination in Q(p,v)."""
from sympy import symbols,Rational as Q,Poly,QQ,integrate,invert,cancel,resultant,expand,discriminant
p,v,s,t,x=symbols("p v s t x")
J=lambda q:integrate(q.subs(t,x),(x,0,t))
H=t*(1-5*t+5*t*t)
F=p+(t-1)/3
R=p+(t-1)/5
k=Q(35,12)
C=cancel((J(H)+H*F)/k)
C3=cancel(C/t)
Cs=C*(t-1)
theta=-k/p
Hs=H+theta*C
Pi=(t-v)*Cs
q=cancel((F*R-t*(t-1)/15)/k)
assert cancel(J(C)+H*q-C*R)==0
assert cancel(C3.subs(t,0)-4*(3*p-1)/35)==0
assert cancel(C3.subs(t,1)-(12*p+1)/35)==0
Cub=cancel(35*C3.subs(t,v))
guard=p*v*(v-1)*(3*p-1)*(12*p+1)*Cub
JP0=J((t*t-1)*Hs)
JPi=J(Pi)
JCs=J(Cs)
assert all(cancel(a.subs(t,1))==0 for a in (JP0,JPi,JCs))
assert all(cancel(a.subs(t,0))==0 for a in (JP0,JPi,JCs))
psi=cancel((v*v-1)*(s-Hs.subs(t,v))/Cs.subs(t,v))

L=Poly(C3,t,domain=QQ.frac_field(p,v))
d=Poly(H*(t-1)*(t-v),t,domain=L.domain)
inv=invert(d,L)
assert (d*inv).rem(L).as_expr()==1
def pair(f):
    n,d=cancel(f).as_numer_denom()
    assert cancel(guard**4/d).is_polynomial(p,v)
    return n,d
for u in inv.all_coeffs():pair(u)
pair(psi)
def residue(Jp):
    val=(Poly(Jp,t,domain=L.domain)*inv).rem(L).nth(2)
    return cancel(s*Cs.subs(t,v)*val+v*Jp.subs(t,v))
D6=cancel(residue(JPi))
R2=cancel(residue(JP0)+psi*residue(JCs))
B=Q(3,2)*(F*F-k*q)
K1=(q*(F-R)+q.diff(t)*B)*Q(5,6)
G=(t-1)*(J(Hs)+s*(F+theta*q)+(s-Hs)*(JCs+s*((t-1)*q+K1))/Cs)-J(J(Hs))+s*(B+theta*K1)
G=cancel(G.subs(t,v))
Dnum,_=pair(D6)
Rnum,_=pair(R2)
Gnum,_=pair(G)
assert Poly(Dnum,s).degree()==1
assert Poly(Gnum,s).degree()==2
print("True masked D6/R2 residues and actual ninth marked equation, with all specialized denominators guarded.")

a=1176*p*p+280*p*v-434*p-35*v+39
l=216*p*p+120*p*v-114*p-15*v+14
assert expand(resultant(Dnum,Gnum,s)-450*v**6*(v-1)**5*a*Cub**2)==0
assert expand(resultant(Rnum,Gnum,s)+900*v**6*(v-1)**6*(35*v-39)*l*Cub**4)==0
assert a.subs(p,Q(1,8))==Q(25,8)
assert expand(a.subs(v,Q(39,35))-2*p*(588*p-61))==0
m=2016*p*p-504*p+19
assert expand(7*l-3*a+m)==0
assert Poly(m,p).is_irreducible
assert Poly(a.subs(v,Q(5,4)-6*p),p).rem(Poly(m,p)).is_zero
print("Both necessary resultants: one rational contact or the irreducible quadratic polar branch.")

pa,va,sa=Q(61,588),Q(39,35),-Q(2425488,153125)
a_case={p:pa,v:va}
d=Poly(Dnum.subs(a_case),s)
assert d.degree()==1 and d.eval(sa)==0
assert cancel(R2.subs({**a_case,s:sa}))==-Q(443695363488,1608482421875)
mod=Poly(m,p,domain=QQ)
vb=Q(5,4)-6*p
sb=3*p/64-Q(5,512)
def red(f):
    n,d=cancel(f).as_numer_denom()
    a,b=[Poly(x,p,domain=QQ).rem(mod)for x in (n,d)]
    assert b.gcd(mod).degree()==0
    return (a*invert(b,mod)).rem(mod).as_expr()
d=Poly(Dnum.subs(v,vb),s)
assert red(d.nth(1))!=0 and red(d.eval(sb))==0
assert red(R2.subs({v:vb,s:sb},simultaneous=True))!=0
print("Both polar branches fail the original R2 residue at the unique same height required by D6.")
