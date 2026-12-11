import sympy as S

p, q, tau, k, cp, cq = S.symbols("p q tau k cp cq")
# With the two supported corrections and a genuinely affine multiplier,
# the (c-tau) moment has these two coefficients and no contribution at tau.
Qp, Qq = k*(p-tau), k*(q-tau)
delta = (p-tau)*cp/Qp**2 + (q-tau)*cq/Qq**2
assert S.cancel(delta-cp/(k**2*(p-tau))-cq/(k**2*(q-tau))) == 0
sol = S.solve(delta,cq)[0]
assert S.cancel((cp/Qp**2+cq/Qq**2).subs(cq,sol)
                -cp*(q-p)/(k**2*(p-tau)**2*(q-tau))) == 0
print("the weighted affine-root moment forces both genuine host corrections and the ghost pool")
