import sympy as s
z,r,X=s.symbols('z r X')
P=3*z*z-15*z+20
S5=lambda v:-(v*(z-2)**2+z*z-7*z+12)/P
D=lambda v:S5(v)+(3+z+r)/5
K=X*(X-2)*(X-z)
Q=-2*(3*z*z-9*z+4)*X*X+(9*z**3-21*z*z-8*z+20)*X-18*z**3+66*z*z-60*z
Bstar=lambda x:(x*x*(x-2)*(x-z)*Q.subs(X,x)/(12*P))
Mr=s.factor(-Bstar(r)/D(r))
C=s.factor(K.subs(X,r)**2/(2*Mr))
V=s.factor(r+r*(r-1)*(2*z+1-3*r-5*C))
tau=s.factor(V*(r-2)*(r-z)/Mr)
A0=-(C-tau*(X-r))*Q-6*P*D(X)*(X-2)*(X-z)
J0=-D(X)*(s.diff(K,X)+5*C*(X-1))+tau*X*Q/(12*P)+5*tau*D(X)*(X-r)*(X-1)
A=s.Poly(s.cancel(A0/(X-r)),X)
B=s.Poly(s.cancel(J0/(X-r)),X)
H=s.Poly(D(X)*(X-1),X)

Z0=s.Poly(s.cancel(((X-r)*(X-1)*(C-tau*(X-r))-J0)/(X-r)),X)
assert A.degree()==Z0.degree()==2
assert s.cancel(A0.subs(X,r)) == s.cancel(J0.subs(X,r)) == 0
An=s.Poly(s.fraction(s.factor(A.as_expr()))[0],X,z,r).primitive()[1].as_expr()
Zn=s.Poly(s.fraction(s.factor(Z0.as_expr()))[0],X,z,r).primitive()[1].as_expr()
assert s.Poly(An,z,r,X).degree_list()==s.Poly(Zn,z,r,X).degree_list()==(8,4,2)
import flint
c=flint.fmpz_mpoly_ctx.get(("z","r","x"),"lex")
f=lambda p:c.from_dict({m:int(k) for m,k in s.Poly(p,z,r,X).terms()})
F=f(An).resultant(f(Zn),"x")
fac=F.factor()[1]
assert F.degrees()==(32,16,0)
assert sorted((a.degrees(),e) for a,e in fac)==[
    ((0,1,0),1),((1,0,0),1),((7,3,0),1),((24,12,0),1)]
assert all(f(v).gcd(F).degrees()==f(v).degrees() for v in (z,r))
print("shared at clean10: exact padded projection z*r*(7,3)*(24,12)")
v,k=s.symbols('v k')
d5=lambda v:132*v**5-330*v**4+300*v**3-120*v**2+20*v-1
D4=s.cancel((d5(v)-d5(k))/(v-k))
assert s.fraction(D4)[1]==1 and s.degree(D4,v)==4
r4=s.Poly(s.cancel(X**4*D4.subs(v,k*v/X)),v,X,k).as_expr()
oldq=s.Poly(s.cancel((8*r4.subs(v,z)-z**2*P*r4.subs(v,2))/(z-2)),z,X,k)
assert oldq.degree_list()[:2]==(3,4)
print("normalized fixed old-q marker after exact z-2 division: bidegree (3,4)")
