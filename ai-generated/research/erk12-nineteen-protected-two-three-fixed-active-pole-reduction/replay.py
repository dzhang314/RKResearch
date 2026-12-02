import sympy as s

t, P, Z, q, psi, f, y = s.symbols("t P Z q psi f y")
kappa = P*(Z-1)*(Z-t)/((P-1)*(P-t))
c1 = (Z-t)*(Z-P)/((t-1)*(P-1))
ct = psi*t*(Z-1)*(P-Z)/((t-1)*(P-t))
cP = kappa*f
V = (y-1)*(y-t)*(y-P)*(y-Z)*(y-q)
for equality in [{Z:q}, {P:q}]:
    Vp = s.diff(V.subs(equality), y)
    B1 = c1.subs(equality)*Vp.subs(y, 1)
    Bt = t*ct.subs(equality)*Vp.subs(y, t)
    assert s.factor(Bt/B1-psi*t*t*(t-q)/(1-q)) == 0
    if Z in equality:
        BP = P*cP.subs(equality)*Vp.subs(y, P)
        assert s.factor(BP/B1-f*P*P*(P-q)/(1-q)) == 0
for m in (2,3):
    rho = y**m*(y-q)
    assert s.integrate(rho, (y,0,q)) == -q**(m+2)/((m+1)*(m+2))
    psi0 = (1-q)/(t*t*(t-q))
    ip = (rho.subs(y,1)*(t-q)+psi0*rho.subs(y,t)*(q-1))/(t-1)
    assert s.factor(ip - (1-q)*q**(m-2)) == 0
print("fixed-active pole: both confluent adjacent closures and exact primitive ratios")
