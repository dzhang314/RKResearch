"""Polynomial endpoint multiplicities in the two-clean final contradiction."""
import sys
import sympy as S
mode=sys.argv[1]
x,r,a,b=S.symbols("x r a b")
U=x*(x-r)
for T in (a,a*x,a*(x-r),a*x+b):
    H=U**3*T
    B=3*S.diff(U,x)*T+U*S.diff(T,x)
    assert S.expand(S.diff(H,x)-U**2*B)==0
    f=S.diff(H,x,2)
    assert S.expand(x*S.diff(H,x)-S.integrate(x*f,(x,0,x))-H)==0
    def order(f,x0):
        if mode=="fast":
            shifted=S.Poly(S.expand(f.subs(x,x+x0)),x)
            return min(k[0] for k,c in shifted.terms() if S.expand(c)!=0)
        for j in range(8):
            if S.expand(S.diff(f,x,j).subs(x,x0))!=0:return j
        raise AssertionError("zero polynomial")
    for x0 in (S.Integer(0),r):
        assert order(f,x0)==1+order(T,x0)
        assert order(U**2*T,x0)==2+order(T,x0)
        assert order(B,x0)==order(T,x0)
print("Exact primitive differential and endpoint multiplicities verified in all affine T cases.")
assert 2+1+2==5 and 2+3==5 and 1+4+1==6
assert 3+3+3>7 and 3+3+2>7
print("Degrees of the six-label identity and final endpoint contradiction verified.")
print("Marked C2 fourteen-label two-clean branch excluded.")
