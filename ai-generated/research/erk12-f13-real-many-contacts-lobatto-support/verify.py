"""Exact small degree/support dispatch for the many-contact boundary."""
import sympy as S
X=S.symbols("X")
J=X**5-S.Rational(5,2)*X**4+S.Rational(25,11)*X**3-S.Rational(10,11)*X**2+S.Rational(5,33)*X-S.Rational(1,132)
w=X*(1-X)
def i(p):return sum(v/(k[0]+1)for k,v in S.Poly(S.expand(p),X).terms())
assert all(i(w*X**k*J)==0 for k in range(5))
Xi=i(w*J**2)
assert Xi==S.Rational(1,9513504)>0
K=X*(X-1)*J
assert all(i(X**k*K)==0 for k in range(5))
assert i(K*J)==-Xi
assert len(S.Poly(J,X).intervals(inf=0,sup=1))==5
for n in (0,1):
    for terminal_off in (0,1):
        D=7+n+terminal_off
        assert D+2<=11 and 2+(D-4)+2<=9
assert 11-5+1==7 and 10-4+1==7
for G,m in [(11,6),(10,5)]:
    for k in range(0,m-1):
        assert G-k-7+1==m-k-1
        assert G-k-(m-k)+1==6
print("exact signed Gauss/Lobatto divisor moments and xi=1/9513504")
print("grade-seven and final-jump covector counts, 7/8/9 pooled-label cases")
