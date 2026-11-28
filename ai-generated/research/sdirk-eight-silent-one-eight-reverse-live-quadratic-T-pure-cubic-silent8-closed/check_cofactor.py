"""Generic exact shifted Legendre checks for the low-degree signed cofactor."""
from flint import fmpq as Q,fmpq_mpoly_ctx
C=fmpq_mpoly_ctx.get(('a','b','c','X'),ordering='lex')
a,b,c,X=C.gens()
Z=C.constant(0)
l3=[Q(-1,20),Q(3,5),Q(-3,2),Q(1)]
l4=[Q(1,70),Q(-2,7),Q(9,7),Q(-2),Q(1)]
def ev(v):
    return sum(q*X**i for i,q in enumerate(v))
def int_X(P,j=0):
    z=Z
    for (a,b,c,k),q in P.to_dict().items():
        z+=C.from_dict({(a,b,c,0):q/Q(k+j+1)})
    return z
def W(P):
    z=Z
    for (a,b,c,k),v in P.to_dict().items():
        for j in range(k):
            z+=C.from_dict({(a,b,c,k-1-j):v/Q(j+1)})
    return z
S,F=ev(l3),ev(l4)
for j in range(3):assert int_X(S,j)==0
for j in range(4):assert int_X(F,j)==0
assert int_X(S,3)==Q(1,2800)
assert S*W(F)-F*W(S)==Q(1,2800)
T=a+b*X+c*X**2
assert W(T**2*F)==T**2*W(F)
S0=a*F+b*S
assert S0*W(T**2*F)-T**2*F*W(S0)==b*T**2/Q(2800)
print('Generic exact quadratic T and L3/L4 cofactor identities verified.')
