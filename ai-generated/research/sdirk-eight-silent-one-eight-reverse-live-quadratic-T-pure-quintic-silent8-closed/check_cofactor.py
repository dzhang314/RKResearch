"""Verify the shifted fifth Legendre and exact quadratic numerator product."""
from flint import fmpq as Q,fmpq_mpoly_ctx
C=fmpq_mpoly_ctx.get(('a','b','c','X'),ordering='lex')
a,b,c,X=C.gens();Z=C.constant(0)
l3=[Q(-1,20),Q(3,5),Q(-3,2),Q(1)]
l4=[Q(1,70),Q(-2,7),Q(9,7),Q(-2),Q(1)]
l5=[Q(-1,252),Q(5,42),Q(-5,6),Q(20,9),Q(-5,2),Q(1)]
def ev(v):return sum(z*X**i for i,z in enumerate(v))
def W(A):
    z=Z
    for (a,b,c,k),x in A.to_dict().items():
        for j in range(k):z+=C.from_dict({(a,b,c,k-1-j):x/Q(j+1)})
    return z
S3,S4,S=map(ev,(l3,l4,l5))
assert S==(X-Q(1,2))*S4-Q(4,63)*S3
T=a+b*X+c*X**2
assert S*W(S4)-S4*W(S)==Q(-1,44100)
assert W(T*T*S4)==T*T*W(S4)
assert S*W(T*T*S4)-T*T*S4*W(S)==-T*T/Q(44100)
print('Exact pure quintic signed cofactor and adjacent coprimality verified.')
