import sympy as s
r, X = s.symbols("r X")
K = r**2 - 4*r + 1
u = -r*(r+1)/K
B = -r**3*(r-2)/(2*r-1)
C = r**3*(r-2)*(r+1)**2*(5*r*r-14*r+5)/K**4
nodes, vals = (1, r, u), (1, B, C)
S = s.prod(X-y for y in nodes)
Q0 = X*S
Qb = -X*((r**3+1)*X**2-6*r*(r*r-r+1)*X
         +3*r*r*(r+1))/((2*r-1)*K)
assert Qb.subs(X,0) == 0
for y,v in zip(nodes,vals):
    assert s.cancel(Qb.subs(X,y)-v) == 0
L0 = (r-1)**2*X/(10*(r-2)) + r*(r+1)*(3*r*r-7*r+3)/(20*(r-2)*K)
Lb = K*X/(2*(r-2)*(2*r-1)) - r*(r**3+1)/(4*(r-2)*(2*r-1)*K)
J0, Jb = s.Poly(Q0,X).integrate(), s.Poly(Qb,X).integrate()
for J,L in [(J0,L0),(Jb,Lb)]:
    for y,v in zip(nodes,vals):
        assert s.cancel(J.eval(y)-v*L.subs(X,y)) == 0
target = -X**2*(r-X)*(X-1)*(K*X+r*r+r)**2/(10*(r-2)*(2*r-1)*K)
assert s.cancel(Lb*J0.as_expr()-L0*Jb.as_expr()-target) == 0
print("PASS: normalized fourth-regular affine fits and factorization")
