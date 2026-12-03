import sympy as S

T,s,y,z=S.symbols("T s y z")
J=lambda f,t:S.integrate(f,(T,0,t))
assert S.expand(J((T-s)*(T-y),y)-y*y*(3*s-y)/6)==0
assert S.expand(S.Matrix([[s,y],[s*s,y*y]]).det()-s*y*(y-s))==0
L=(S.S.One,S.Integer(3),z)
V=S.Matrix([[x**j for x in L]for j in range(3)])
ws=V.inv()*S.Matrix([z,z**2/2,z**3/3])
assert S.Matrix([[x**j for x in L[:2]]for j in range(3)])*S.Matrix([S.Rational(9,4),S.Rational(3,4)])==S.Matrix([3,S.Rational(9,2),9])
a=S.Rational(9,4)+27*S.Rational(3,4)-S.Rational(81,4)
assert a==S.Rational(9,4)
f=ws.dot(S.Matrix([x**3 for x in L]))-z**4/4-ws[0]
assert S.cancel(f-z**2*(z-3)**3/(12*(z-1)))==0
print("One shared physical column: exact at-origin Vandermonde and original two-off ratio.")
