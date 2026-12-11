import sympy as S

X, x, y, z, P, w = S.symbols("X x y z P w", nonzero=True)
u = (x, y, z)
T = (X-x)*(X-y)*(X-z)
mass = []
for i, a in enumerate(u):
    coeff = -P*w
    for j, b in enumerate(u):
        if i != j:
            coeff *= (-P-b)/(a-b)
    mass.append(coeff/a)
for k in range(1, 4):
    assert S.cancel(sum(b*a**k for b,a in zip(mass,u))-w*(-P)**k) == 0
assert S.cancel(T.subs(X,0)*(sum(mass)-w)+w*T.subs(X,-P)) == 0
fourth = sum(b*a**4 for b,a in zip(mass,u))
assert S.cancel(fourth-w*P**4+P*w*(P+x)*(P+y)*(P+z)) == 0
print("three genuine nonzero status weights give the exact host mass and fourth residual")
