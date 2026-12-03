import sympy as S
Y,a,b,c,x,y,t,u=S.symbols("Y a b c x y t u")
J=lambda p,x:S.Poly(p,Y).integrate().eval(x)
eq=lambda a,b: S.expand(a-b)==0
C=a*(b-a)*(b-2*a)/2
assert eq(a*(a-b)*(a-c)-C,a*(a-b)*(b-2*c)/2)
assert eq(J(Y*(Y-b)*(Y-c),c),c**3*(2*b-c)/12)
assert eq(J(Y*(Y-b)*(Y-c),c).subs(b,2*c),c**4/4)
E=b*b*(2*c-x)*(b-2*c)*(c-x)+c*c*(2*b-x)*(2*b-c)*(b-x)
K=3*x*x-5*x*(b+c)+10*b*c
E=S.factor(E.subs({b:1,c:t,x:u}))
K=S.factor(K.subs({b:1,c:t,x:u}))
T=5*t*t-14*t+5
assert eq(S.Poly(E,u).LC(),-(t-1)*(t*t-t+1))
assert eq(S.Poly(K,u).LC(),3)
assert eq(S.resultant(K,E,u),4*t*t*(t-1)**2*T**2)
assert eq(S.discriminant(K,u),5*T)
print("Original cubic pivot polar excluded; live normalized resultant forces the missing-tap double root.")

P=Y*(Y-x)*(Y-y)
assert eq(J(P,x)*J(Y*P,y)-J(P,y)*J(Y*P,x),x**3*y**3*(x-y)**3/120)
L=Y*(Y-a)*(Y-c)*(Y-x)
R=Y*(Y-a)*(Y-b)*(Y-x)
assert eq(J(L,a)*J(R,x)-J(R,a)*J(L,x),-a**3*x**3*(x-a)**3*(b-c)/120)
print("Other pure fifth and return of the first label have nonzero true two-moment determinants.")

B=Y*(Y-b)*(Y-c)*(Y-x)
Bb=3*b*b-5*b*(c+x)+10*c*x
Bc=3*c*c-5*c*(b+x)+10*b*x
assert eq(J(B,b),-b**3*Bb/60)
assert eq(J(B,c),-c**3*Bc/60)
R1=Bb.subs({b:1,c:t,x:5*(1+t)/6})
R2=Bc.subs({b:1,c:t,x:5*(1+t)/6})
assert eq(S.Poly(R1,t).LC(),S.Rational(25,3))
assert eq(S.Poly(R2,t).LC(),-S.Rational(7,6))
assert S.resultant(T,R1,t)==S.resultant(T,R2,t)==-50
print("Returning either of the other two labels violates the pooled scalar hull; both exact resultants = -50.")
