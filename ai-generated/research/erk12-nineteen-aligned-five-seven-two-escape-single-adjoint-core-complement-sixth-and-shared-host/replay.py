import sympy as S

X, t, d, r, v = S.symbols("X t d r v", nonzero=True)
p = 2*t
D2 = -d**2/2
V3, V4 = -d*t**2/4, d*t**2
V6 = d*r**2*(r-p)/(4*t)

def J(f):
    return S.integrate(f, (X, 0, X))

l2 = -2 + 4*t/(3*d)
l3 = -2*d + t*(p-X)/d
assert S.cancel(t**2*d/2 - (t**3/3 + l2*V3)) == 0
assert S.cancel(-2*d*t**2 + 4*t**3 - (p**3/3 + l2*V4)) == 0
assert S.cancel(t**2*d**2/2 - (t**4/4 + l3.subs(X,t)*V3)) == 0
assert S.cancel(-2*d**2*t**2 + 4*t**4 - (p**4/4 + l3.subs(X,p)*V4)) == 0
H = X*(X-t)*(X-p)
assert S.expand(J(H) - X**2*(X-p)**2/4) == 0
difference = J(H).subs(X,r) + (l3.subs(X,r)-3*t*l2)*v - v*H.subs(X,d)/D2
assert S.cancel(difference - (r**2*(r-p)**2/4 + (t/d)*(p-r)*v)) == 0
print("the actual sixth-row cubic moment gives the normalized cubic read")

Q = X*(X-p)*((r-t)*X-t*r)
assert S.expand(Q-(r*H-t*X**2*(X-p))) == 0
assert S.cancel(Q.subs(X,t)-4*t*V3*(t-p)/d) == 0
assert S.cancel(Q.subs(X,r)-4*t*V6*(r-p)/d) == 0
assert S.expand(J(Q).subs(X,p)-(4*t**5/3)) == 0
assert S.expand(S.diff(J(Q),r) - X**2*(X-p)**2/4) == 0
print("a genuine grade-four prefix-zero input recovers the sixth clock from a clean seventh")
