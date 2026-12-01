"""Exact polynomial left witnesses for the lone-late-raw three-plane classification."""
import sympy as s
X,y=s.symbols("X y")
J=lambda P:s.integrate(P,X).expand()
Q=s.Rational
A=[X**3-Q(3,4)*X**2,X**4-Q(3,5)*X**2,X**5-Q(1,2)*X**2]
B=[X**2-Q(2,3)*X,X**3-Q(1,2)*X,X**4-Q(2,5)*X]
C=[X**3-Q(6,5)*X**2+Q(3,10)*X,
   X**4-Q(6,5)*X**2+Q(2,5)*X,
   X**5-Q(8,7)*X**2+Q(3,7)*X]
cases=[
  (A,range(2,7),[-4*(y-1),-4*(2*y+1),-8*(y-7),10*(y-1),5*(y+2),
     5*(y-16),-6*(y-1),-6,36],-y**4*(y-1)**3),
  (B,range(1,6),[-3*(y-1),-3*(2*y+1),-3*(2*y-11),8*(y-1),4*(y+2),
     4*(y-13),-5*(y-1),-5,25],-y**3*(y-1)**3),
  (C,range(2,7),[-10*(y-1)*(7*y-3),-10*(7*y**2+2*y-3),-20*(7*y**2-34*y+15),
     15*(y-1)*(7*y-3),5*(7*y**2+14*y-9),10*(7*y**2-70*y+33),
     -7*(y-1)*(7*y-3),-21*(2*y-1),126*(2*y-1)],
     -y**3*(y-1)**3*(7*y-4)*(7*y-3)/6)]
for Pset,degrees,witness,residual in cases:
    coeff=lambda z:[s.expand(z).coeff(X,k) for k in degrees]
    rows=[]; vals=[]
    for P in Pset:
        p=P.subs(X,1); jP=J(P).subs(X,y)
        assert J(P).subs(X,1)==0
        rows += [coeff(P)+[p,0,0,0],coeff(X*P)+[0,-jP,p,0],coeff(J(P))+[0,0,0,-p]]
        vals += [jP,0,0]
    M=s.Matrix(rows); b=s.Matrix(vals); q=s.Matrix([witness])
    assert s.Matrix([coeff(P) for P in Pset]+[coeff(X*P) for P in Pset]).rank()==5
    assert all(s.expand(z)==0 for z in q*M)
    assert s.expand((q*b)[0]-residual)==0
    print("Five-dimension span and exact polynomial left witness:",s.factor(residual))
# At this point (M,b) are the two-moment case; test explicit rational row combinations.
E=s.eye(9)
q_d=s.Matrix([[10,10,20,-15,-5,-10,7,0,0]])
checks=[
    (Q(3,7),q_d,-Q(72,16807)*E[6,:],-Q(72,16807)),
    (Q(3,7),s.Matrix([[-130,-190,-140,225,105,70,-119,0,0]]),
     2*(E[7,:]-E[5,:]),Q(144,16807)),
    (Q(4,7),q_d,Q(72,16807)*E[6,:],0),
    (Q(4,7),s.Matrix([[-190,-100,-560,240,35,280,-91,0,0]]),
     3*(E[5,:]-E[7,:]),Q(1152,16807)),
    (Q(4,7),s.Matrix([[10,0,60,-15,0,-35,7,0,0]]),E[8,:],0)]
for r,q,lhs,rhs in checks:
    assert q*M.subs(y,r)==lhs and (q*b.subs(y,r))[0]==rhs
print("Five specialized rational row identities passed; 3/7 violates eta=d*alpha.")
L=924*X**6-2772*X**5+3150*X**4-1680*X**3+420*X**2-42*X+1
den,T=s.Poly(L.subs(X,Q(3,7)*X),X).clear_denoms(convert=True)
A101=s.Poly(L,X,modulus=101); B101=s.Poly(T,X,modulus=101)
assert den==16807 and int(B101.LC())%101==76 and A101.resultant(B101)%101==96
print("3/7 independently has nonzero mod-101 Legendre resultant 96.")
