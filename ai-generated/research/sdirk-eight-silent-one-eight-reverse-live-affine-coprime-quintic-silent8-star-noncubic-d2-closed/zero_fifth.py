from gates import *
from flint import fmpz,nmod_poly,fq_default_ctx,fq_default_poly_ctx,fmpz_mod_poly_ctx
from collections import Counter

def mod(q,p):
    return int(q.numerator)*pow(int(q.denominator),-1,p)%p
def reductions(A,K,W,ss):
    ta,ua,ga,sa=ss
    out=[K(0)]*(A.degrees()[3]+1)
    for (i,j,k,l,m),q in A.to_dict().items():
        out[l]+=mod(q,K.characteristic())*ta**i*ua**j*ga**k*sa**m
    return W(out)
def factors(f):
    z,v=f.factor();k=f**0*z
    for g,e in v:k*=g**e
    assert k==f
    return v
