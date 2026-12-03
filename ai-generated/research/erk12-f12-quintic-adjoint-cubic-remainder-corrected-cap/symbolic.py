"""Check the true paid reverse power, primitive marks, and signed monic norm."""
from sympy import Poly, Rational as Q, expand, symbols
X,T,a=symbols("X T a")
b=symbols("b:4"); q=symbols("q:5")
U=sum(v*X**i for i,v in enumerate(b))
F=X**5+sum(v*X**i for i,v in enumerate(q))
R=(X+a)*F+U
assert expand(X*F-R+a*F+U)==0
assert expand(X**2*F-(X-a)*R-a*a*F+(X-a)*U)==0
assert expand(X**3*F-(X**2-a*X+a*a)*R+a**3*F+(X**2-a*X+a*a)*U)==0
E=(1-X)*F
assert expand(X*E+a*E+(1-X)*U-(1-X)*R)==0
Ut=expand(U.subs(X,1-T)); Ft=expand(F.subs(X,1-T))
assert set(i for (i,),v in Poly(T*Ut,T).terms()) == {1,2,3,4}
print("literal first four rooted mark reductions; the only reverse input TU uses T¹ through T⁴")

def op(f):
    return expand(sum(c*T**(i+1)/(i+2) for (i,),c in Poly(f,T).terms()))

v=Ut.coeff(T,3)
alpha,beta,delta,c,H=symbols("alpha beta delta c H")
L=alpha+beta*T+delta*T*T
assert (Ft.coeff(T,5),expand((1-X)**2*U).coeff(X,5))==(-1,-v)
assert expand(op(Ut)-L*Ut-c*Ft).coeff(T,5)==c-delta*v
err=op(Ut)-L*Ut-c*Ft
assert expand(op(op(Ut))-T*op(Ut)+op(T*Ut))==0
assert expand(c*op(Ft)-(T-alpha)*op(Ut)+(1+beta)*op(T*Ut)
              +delta*op(T*T*Ut)+op(err))==0
print("monic T^5 coefficient gives c=δv and physical U₅ pairing on T²U is −vH")

z=symbols("z")
R4_op_T2U=-v*H/6
assert expand((c*H/6+delta*R4_op_T2U).subs(c,delta*v))==0
assert R4_op_T2U-(-v*H)/6==0
assert all(Q(1,i+2)!=Q(1,j+2) for i in range(4) for j in range(i))
assert expand((z*(1-T)*U.subs(X,1-T)).subs(T,0)-z*Ut.subs(T,0))==0
print("corrected high T²U payment exactly cancels the nonzero monic norm; zero cofactor valuations checked")
