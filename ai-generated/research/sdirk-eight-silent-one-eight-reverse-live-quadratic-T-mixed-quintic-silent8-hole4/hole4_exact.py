"""Exact 6-by-6 Sylvester determinant over the finite head and tail algebra."""
from hole4_residue import *
from flint import fmpz_mpoly_ctx
from math import lcm

Z=fmpz_mpoly_ctx.get(('w','v','u','g'),ordering='lex')
wz,vz,uz,gz=Z.gens()
Vz=vz*vz-2;Uz=uz**3-4*uz*uz-uz+2

def zints(A,i=4):
    D={e:a/(2**(e[0]+e[1])) for e,a in A.to_dict().items()}
    m=max(e[i] for e in D)
    den=lcm(*(int(a.denominator) for a in D.values()))
    R=[{} for _ in range(m+1)]
    for e,a in D.items():
        assert not e[5] and (den*a).denominator==1
        R[e[i]][e[:4]]=int((den*a).numerator)
    return [Z.from_dict(d) for d in R],den
def zcub(A):
    D={e[:4]:8*a/(2**(e[0]+e[1])) for e,a in A.to_dict().items()}
    assert all(w.denominator==1 for w in D.values())
    assert D[(3,0,0,0)]==1
    return Z.from_dict({e:int(a.numerator) for e,a in D.items()})
def resdet(A,B,Cz):
    m,n=len(A)-1,len(B)-1
    R=[]
    for D,v in ((A,n),(B,m)):
        for i in range(v):
            R.append({i+j:z for j,z in enumerate(reversed(D)) if z})
    zz=A[0]*0
    cur={0:zz+1}
    for row in R:
        nxt={}
        for v,b in cur.items():
            for j,a in row.items():
                p=1<<j
                if v&p:continue
                c=(((a*b)%Cz)%Vz)%Uz
                if (v>>(j+1)).bit_count()&1:c=-c
                nxt[v|p]=nxt.get(v|p,zz)+c
        cur={i:v for i,v in nxt.items() if v}
    assert len(cur)==1
    return next(iter(cur.values()))

@lru_cache(None)
def exact(front):
    M,(H,W),geo,guards=setup(front)
    A,da=zints(H);B,db=zints(W)
    A0=resdet(A,B,zcub(M.Cub))
    U=C.from_dict({(*e,0,0):a*2**(e[0]+e[1]) for e,a in A0.to_dict().items()})
    assert M.red(U)==U and U.degrees()[3:]==(136,0,0)
    ds=(9,2,2,3,3,0,0,8)
    G=M.prod(v**d for v,d in zip(guards,ds))
    W0=M.quo(U,G,3)
    assert W0.degrees()[3:]==(85,0,0)
    print(front,'exact diagonal Γ136 and true gamma deflation gamma9, gap2/2/3/3, P4^8, retained degree85',flush=True)
    return U,W0,(da,db)

if __name__=='__main__':
    for f in ('star','arithmetic'):exact(f)
