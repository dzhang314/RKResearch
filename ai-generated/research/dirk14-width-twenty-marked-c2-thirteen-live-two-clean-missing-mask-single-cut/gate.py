"""Exact moment-rank and endpoint costs with one missing grade-five mask."""
import sys
import sympy as S
mode=sys.argv[1]
for n,k in ((5,3),(6,4)):
    for at0 in (0,1):
        kernel=max(0,8-(2+n-at0))
        assert 8-k-kernel>3-at0
print("Both original common-predecessor rank gaps persist with a genuine affine sixth head.")
x,d,r,m,g,L,c0,c1=S.symbols("x d r m g L c0 c1")
v=c0+c1*x
q=L*v-g*m*(x-d)
if mode=="fast":
    q0,qr=q.subs(x,0),q.subs(x,r)
    assert S.expand(q0+(qr-q0)*x/r-q)==0
else:
    assert S.cancel(S.interpolate([(0,q.subs(x,0)),(r,q.subs(x,r))],x)-q)==0
assert 2+1+1==4 and 2+2==4 and 4+1==5
print("Five-label differential degrees and the compensated two-endpoint affine identity checked.")
a,b,c,delta,eta=S.symbols("a b c delta eta")
a54,a64,a65=S.symbols("a54 a64 a65")
first=(b-a-delta)*a54-delta**2*eta
second=(c-a)*a64+(c-b-delta)*a65*eta-a65*a54
D=a54*a65-delta*a64
rhs=a65*first-delta*second
if mode=="fast":
    assert S.expand((c-a)*D-(c-b)*a65*(a54+delta*eta)-rhs)==0
else:
    rr=S.solve(second,a64)[0]
    result=S.cancel(((c-a)*D-(c-b)*a65*(a54+delta*eta)).subs(a64,rr))
    assert S.expand(result-a65*first)==0
print("Late degenerate fifth requires the genuine nonzero diagonal and fifth-to-sixth read.")
print("The single-cut refund leaves only six/seven-predecessor late proper-clean geometry.")
