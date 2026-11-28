"""Exact general quintic cofactor, delta and literal pure-L5 specialization."""
from flint import fmpq as Q, fmpq_mpoly_ctx
C=fmpq_mpoly_ctx.get(('X','r','sigma','beta','q0','q1'),ordering="lex")
X,r,sigma,beta,q0,q1=C.gens()
L=[
 (1,),
 (-1,2),
 (1,-6,6),
 (-1,12,-30,20),
 (1,-20,90,-140,70),
 (-1,30,-210,560,-630,252),
]
def poly(a):return sum(c*X**i for i,c in enumerate(a))
ell=[poly(p)/p[-1] for p in L]
def W(F):
    return sum(C.from_dict({(n-1-i,*e):q/(i+1)}) for (n,*e),q in F.to_dict().items()
               for i in range(n))
def I(F):
    return sum(C.from_dict({(0,*e):q/(n+1)}) for (n,*e),q in F.to_dict().items())
def B(S,P):return S*W(P)-P*W(S)
S=(X-sigma)*ell[4]+beta*ell[3]
assert S==ell[5]+(Q(1,2)-sigma)*ell[4]+(beta+Q(4,63))*ell[3]
assert all(I(X**i*S)==0 for i in range(3))
assert I(X**3*S)==(beta+Q(4,63))/2800
P=-180*beta*ell[2]+2800*beta*(2*r-sigma-Q(1,2))*ell[3]+2800*((r-sigma)**2-beta)*ell[4]
assert B(S,P)==beta*(X-r)**2 and I(P)==I(X*P)==0
S5=ell[5]
PQ=-30*q1*q1*poly(L[2])-140*(2*q0*q1+q1*q1)*poly(L[3])-(630*(q0+q1/2)**2+40*q1*q1)*poly(L[4])
assert B(S5,PQ)==(q0+q1*X)**2
assert all(I(X**i*S5)==0 for i in range(4))
print('exact generalized quintic cofactor on three monic Legendre modes and pure-L5 specialization; delta from paid degree-four defect')
