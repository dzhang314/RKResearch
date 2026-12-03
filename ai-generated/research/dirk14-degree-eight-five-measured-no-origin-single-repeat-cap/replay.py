import sympy as S

T,Z,s,y=S.symbols("T Z s y")
P=(T-s)*(T-y)
J=S.integrate(P,T)
assert S.expand(J.subs(T,y)-y*y*(3*s-y)/6)==0
assert S.expand(J.subs({T:s,y:3*s})-4*s**3/3)==0
print("First original live off row forces y=3s; a return before the second off forces the s pool zero.")

X=(1,3,Z)
A=S.Matrix([[x**j for x in X]for j in range(3)])
r=A.inv()*S.Matrix([Z,Z**2/2,Z**3/3])
R0=S.Matrix([S.Rational(9,4),S.Rational(3,4)])
assert S.Matrix([[x**j for x in X[:2]]for j in range(3)])*R0==S.Matrix([3,S.Rational(9,2),9])
a=(R0.dot(S.Matrix([1,27]))-S.Rational(81,4))/R0[0]
assert a==1
f=r.dot(S.Matrix([x**3 for x in X]))-Z**4/4-a*r[0]
assert S.cancel(f-Z**2*(Z-3)**3/(12*(Z-1)))==0
print("The actual second off cubic ratio has only its forbidden origin or repeated roots.")
