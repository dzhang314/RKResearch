
# Run after tracked clock-one helper prefix and (4,6) geometry prefix (before H0=...).
# Exact branch Wxx=0, equivalently A64=0, uses no pair denominator in its clock constraints.
EE=mul(mul([1,-X],[1,-Z]),[1,-A0,B0])
QQ=s.expand(sum((720//factorial(i))*EE[6-i]*s.prod(u+j for j in range(2,i)) for i in range(2,7)))
q1,q2=[QQ.coeff(u,i) for i in (1,2)]
FF=mul([0,1],mul([-Z,1],[B0,-A0,1]))
Jx=sum(v*s.Rational(1,i+1) for i,v in enumerate(FF))
def numerator(v):
    w=s.cancel(v.subs({A0:NS/Delta,B0:NV/Delta}))
    return s.Poly(s.fraction(w)[0],Z,X,domain=s.QQ).primitive()[1].as_expr()
P1=numerator(q1)
P2=numerator((X-Z)*q2-720*(1-Z)*(1-X)*Jx)
assert [(s.degree(t,X),s.degree(t,Z)) for t in (P1,P2)]==[(4,5),(5,6)]
P=s.Poly(s.resultant(P1,P2,Z),X,domain=s.QQ)
factors=P.factor_list()[1]
assert [(f.degree(),j) for f,j in factors]==[(1,3),(1,11),(3,1),(3,1),(4,1),(19,1)]
assert {f.monic() for f,j in factors if f.degree()<4}=={
    s.Poly(t,X,domain=s.QQ).monic() for t in (X,X-1,*cubics)}
for t in cubics:
    K,r=liftfield(s.Poly(t,X,domain=s.QQ))
    S=lambda v:s.Poly(v.subs(X,K.to_sympy(r)),Z,domain=K)
    g=S(P1).gcd(S(P2)).monic()
    assert g.degree()==1 and g.gcd(S(Delta)).monic()==g
print("both cubic factors give only the already excluded singular geometry",flush=True)
F4=next(f for f,j in factors if f.degree()==4)
K,r=liftfield(F4)
S=lambda v:s.Poly(v.subs(X,K.to_sympy(r)),Z,domain=K)
g=S(P1).gcd(S(P2)).monic()
assert g.degree()==1 and -g.rep.nth(0)==r
print("quartic factor gives the forbidden collision z=x",flush=True)
F19=next(f for f,j in factors if f.degree()==19)
assert F19.is_irreducible
M=31;xr,zr=19,15
Fmod=s.Poly(F19,X,modulus=M)
assert Fmod.degree()==19 and not Fmod.eval(xr) and Fmod.diff().eval(xr)
A=s.Poly(P1.subs(X,xr),Z,modulus=M)
B=s.Poly(P2.subs(X,xr),Z,modulus=M)
assert (A.degree(),B.degree())==(5,6)
T1=next(v for v in s.subresultants(P1,P2,Z) if s.degree(v,Z)==1)
T=s.Poly(T1.subs(X,xr),Z,modulus=M)
assert T.degree()==1 and T.monic()==s.Poly(Z-zr,Z,modulus=M)==A.gcd(B).monic()
K=s.GF(M);x,z=K(xr),K(zr)
ev=lambda v:sum(K.convert(w)*x**i*z**j for (i,j),w in s.Poly(v,X,Z,domain=s.QQ).terms())
d=ev(Delta);S,V=ev(NS)/d,ev(NV)/d
assert (d,S,V)==tuple(map(K,(1,30,6)))
E,pr=quadratic(K,S,V)
c=[E(0),E(0,1),E(S,-1),E(z),E(x)]
assert pr(c[i]-c[j] for i in range(5) for j in range(i)).norm()
m,p,h,W=pair_data(c,pr)
assert (p.norm(),*[v.norm() for v in m[1:4]])==tuple(map(K,(19,13,13,16)))
assert centered(c,E,m,p,prefix(c,E,m,p,W)).norm()==K(9)
print("degree-19 local fiber (31,19,15): centered quadratic norm 9",flush=True)
