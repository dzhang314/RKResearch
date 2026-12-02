"""Exact primitive and low raw tap identities for one quadratic-clean twin."""
import sympy as S
Y,s,a,d=S.symbols("Y s a d")
q=S.Rational
P=Y*(Y-1)*(Y-s)
I=lambda p,z:S.integrate(p,(Y,0,z))
T=S.Matrix([[I(P,1),I(Y*P,1)],[I(P,s),I(Y*P,s)]]).det()
assert S.cancel(T+s**3*(s-1)**3/120)==0
A=-a/(2*(a-s))
assert S.cancel((A*P).subs(Y,a)+(a-1)*a*a/2)==0
assert (A*P).subs(Y,s)==(A*P).subs(Y,1)==(A*P).subs(Y,0)==0
x,b=S.symbols("x b")
r=S.solve([a*x+b-s*s/2,a*a*x+b-s**3/3],[x,b])
assert S.cancel(r[x]-s*s*(2*s-3)/(6*a*(a-1)))==0
assert S.cancel(r[b]-s*s*(3*a-2*s)/(6*(a-1)))==0
assert S.cancel(r[x]*a*a/(2*r[b])-a*(2*s-3)/(2*(3*a-2*s)))==0
print("original early clean s cubic moments and pure old-(Y-1)d interpolation")
print("independent anchored real primitives at 1,s on P_A and Y P_A")
# Same-clock a=p prefix: actual p1 f and s1 cubic obstruction.
t=S.symbols("t")
assert S.expand((t-q(1,3))-q(2,3)*(t-q(1,2))-t/3)==0
assert S.expand(s*s/2-s**3/3-s*s*(3-2*s)/6)==0
assert S.cancel(S.integrate(Y*(Y-s)*(Y-1)**2,(Y,0,s))+s**3*(3*s*s-10*s+10)/60)==0
print("same-clock a=p live-tap/duplicate identities and virtual primitive separation")
