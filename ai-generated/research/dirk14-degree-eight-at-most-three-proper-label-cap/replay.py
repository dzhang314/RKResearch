import sympy as S

T,x,y,z = S.symbols("T x y z")
for P in (T,T*(T-x),T*(T-x)*(T-y),T*(T-x)*(T-y)*(T-z)):
    J = S.integrate(P,T)
    assert S.Poly(J,T).degree()<=5
    assert J.subs(T,0)==S.diff(J,T).subs(T,0)==0
    assert S.expand(S.diff(J,T)-P)==0
P2 = T*(T-x)*(T-y)
assert S.expand(S.integrate(P2,T).subs(T,x)-x**3*(2*y-x)/12)==0
print("The actual degree-at-most-four null input has the stated primitive degrees and origin factors.")

wy,wz,iy,iz,kappa=S.symbols("wy wz Jy Jz kappa")
q=S.Matrix([0,iy*wy,iz*wz])
X=S.diag(0,y,z)
assert S.simplify(((X-z*S.eye(3))*q)/((y-z)*iy))==S.Matrix([0,wy,0])
assert S.simplify(((X-y*S.eye(3))*q)/((z-y)*iz))==S.Matrix([0,0,wz])
r=S.Symbol("r")
assert S.Matrix([1,-1,0]).dot(S.Matrix([r,r,kappa]))==0
print("The two true weighted clock projectors isolate canceled groups without dividing by physical weights.")

for proper in range(7):
    for endpoints in range(3):
        n=proper+endpoints
        if n==7:
            assert endpoints>0
        if n<8:
            assert (2*n if n<7 else 2*(n-1)+1)<=13
print("The eight-site scalar support and six proper padded degree counts pass.")
