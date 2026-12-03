import sympy as S

T,a,u0,u1,v0,v1=S.symbols("T a u0 u1 v0 v1")
V=T**2*(T-1)**2*(T-a)**2
F=V*(u0+u1*T)
G=V*(v0+v1*T)
assert S.expand(F*S.diff(G,T)-G*S.diff(F,T)-V**2*(u0*v1-v0*u1))==0
print("Matched-input primitive double-zero determinant is exactly the square of the common degree-six factor.")

# Independent specialization to the actual changed-origin marked tenth.
r=S.sqrt(94)
K=S.QQ.algebraic_field(r)
b=(74-2*r)/85
e=(1+b)/2
P=16-S.Rational(456,5)*T+144*T*T-68*T**3
Q=T*(1-T)*P
J=lambda f:S.Poly(f,T,domain=K).integrate().as_expr()
U=J(T*P)
P2=(T-e)*U-T*Q/2
c=K.to_sympy(K.from_sympy(P2.subs(T,b)/Q.subs(T,b)))
R2=P2-c*Q
R3=J(Q)+(T-b)*Q
assert K.from_sympy(J(Q).subs(T,b))==K.zero
assert K.from_sympy(J(P2).subs(T,b))==K.zero
C=-S.Rational(272,75)+S.Rational(731,1175)*r
assert K.from_sympy(C)!=K.zero
assert S.Poly(J(R2)*R3-J(R3)*R2-C*T**4*(T-1)**4*(T-b)**4,T,domain=K).is_zero
print("Actual marked tenth gives the exact rank-two eleventh obstruction in Q(sqrt(94)), independently of physical scale.")
