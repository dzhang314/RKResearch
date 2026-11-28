from linear_k_core import *
from math import lcm
C3=fmpq_mpoly_ctx.get(('h','u','t'),ordering='lex')
def tc(P):
    pp={}
    for (j,),q in P.items():
        for (i,k),a in q.items():pp[i,k,j]=Q(int(a.numerator),int(a.denominator))
    return C3.from_dict(pp)
def clear(P,gg):
    p=H.ring.one
    for q in P.values():p=p.lcm(q.denom)
    assert strip(fl(p),gg).is_constant()
    return tc({j:q.numer*p.exquo(q.denom) for j,q in P.items()})
def root_k(K0,K1,S0,S1,gg):
    A=clear(S1*K0-S0*K1,gg)
    B=clear(S1*Lc+S0*L4(t),gg)
    pp=A.resultant(B,'t')
    if not pp:return C.constant(0)
    assert all(k==0 for i,j,k in pp.to_dict())
    return strip(C.from_dict({(i,j):c for (i,j,k),c in pp.to_dict().items() if k==0}),gg)
