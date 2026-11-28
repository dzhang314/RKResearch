"""Rank-safe simpler cofactor: divide the product difference, not its evaluations."""
from flint import fmpq as Q, fmpq_mpoly_ctx
C=fmpq_mpoly_ctx.get(('X','U','V','B','r','a','b'),ordering="lex")
X,U,V,B,r,a,b=C.gens()
L3=X**3-Q(3,2)*X*X+Q(3,5)*X-Q(1,20)
L4=X**4-2*X**3+Q(9,7)*X*X-Q(2,7)*X+Q(1,70)
S=(U+V*X)*L4+B*L3
def W(F):
    return sum(C.from_dict({(n-1-j,*e):q/(j+1)}) for (n,*e),q in F.to_dict().items()
               for j in range(n))
def I(F):
    return sum(C.from_dict({(0,*e):q/(n+1)}) for (n,*e),q in F.to_dict().items())
assert L3*W(L4)-L4*W(L3)==Q(1,2800)
assert all(I(X**j*L4)==0 for j in range(4))
for T in [X-r,X*X+a*X+b]:
    P=T*T*L4
    assert W(P)==T*T*W(L4)
    assert S*W(P)-P*W(S)==(B/2800)*T*T
print('exact simpler cofactor T^2 ell4 for both affine and quadratic T')
