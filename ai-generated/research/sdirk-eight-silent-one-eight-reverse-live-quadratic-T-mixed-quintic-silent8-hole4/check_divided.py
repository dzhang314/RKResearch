"""Universal divided Legendre moments; a genuine hole has nonzero discrepancy."""
from flint import fmpq as R, fmpq_mpoly_ctx
from hole4_model import L3,L4
P=fmpq_mpoly_ctx.get(('q','X','eta'),ordering='lex')
q,x,e=P.gens();z=P.constant(0)
ev=lambda f,zeta:sum((a*zeta**n for n,a in enumerate(f)),z)
def divided(f):
    return sum((a*x**(n-1-j)*q**j for n,a in enumerate(f) for j in range(n)),z)
def I(P0):
    return P.from_dict({(a,0,c):v for (a,b,c),v in P0.to_dict().items() if b==0})+sum(
        (v*q**a*e**c/(b+1) for (a,b,c),v in P0.to_dict().items() if b),z)
p3,p4=ev(L3,q),ev(L4,q)
Q3=p4*divided(L3)-p3*divided(L4)
assert (x-q)*Q3==p4*ev(L3,x)-p3*ev(L4,x)
S=p4*ev(L4,x)+e*Q3
assert I(S)==-e/R(2800)
assert all(I(x**j*S)==-e*q**j/R(2800) for j in range(4))
print('Exact divided shared-hole integrals I(X^j S̃) = −eta q^j / 2800 for j = 0,1,2,3.')
