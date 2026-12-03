import sympy as S
Y,a,b,c,x=S.symbols("Y a b c x")
J=lambda P,t:S.Poly(P,Y).integrate().eval(t)
K=lambda a,b,c: 3*a*a-5*a*(b+c)+10*b*c
P=Y*(Y-a)*(Y-b)*(Y-c)
assert S.expand(J(P,a)+a**3*K(a,b,c)/60)==0
assert S.expand(K(a,b,c)-K(b,a,c)-(a-b)*(3*(a+b)-15*c))==0
assert S.expand(K(a,b,c).subs(b,5*c-a)-2*(2*a-5*c)**2)==0
print("Two distinct proper returns cannot occur before the first pure row.")

P=Y*(Y-a)*(Y-x)
L=P*(Y-c)
R=P*(Y-b)
assert S.expand(J(L,a)*J(R,x)-J(R,a)*J(L,x)
                +a**3*x**3*(x-a)**3*(b-c)/120)==0
print("Same exact cardinal determinant applies to both true marked comparisons on all physical copies.")

U=S.Symbol("U")
Q=U*(U-b)
assert S.expand(S.Poly(Q,U).integrate().eval(b)+b**3/6)==0
assert S.expand(Q.subs(U,a)-a*(a-b))==0
print("The literal second row has its required nonzero first-proper tap.")
