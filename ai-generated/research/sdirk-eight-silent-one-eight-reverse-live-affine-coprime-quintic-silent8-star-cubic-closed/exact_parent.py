from star_model import *
from local_scalar import p,t0,u0,N,spec,uni
from flint import fmpz_mpoly_ctx,fmpz,fmpz_poly,fmpq_poly,nmod_poly
from math import lcm
from itertools import combinations
from collections import defaultdict
Z=fmpz_mpoly_ctx.get(('t','u','g'),ordering='lex')
T,U,G=Z.gens()
UU=U**3-4*U**2-U+2
def mul(A,B):return (A*B)%UU
def load01(A):
    d=lcm(*(int(z.denominator) for z in A.to_dict().values()))
    rr=[Z.constant(0) for j in range(A.degrees()[3]+1)]
    ds=[{} for j in rr]
    for (i,j,k,r,s),v in A.to_dict().items():
        assert i==s==0
        vv=v*d
        assert vv.denominator==1
        ds[r][i,j,k]=int(vv.numerator)
    return [Z.from_dict(vv) for vv in ds],fmpz(d)
def res_rect(A,B):
    m,n=len(A)-1,len(B)-1
    rows=[]
    for Z,v in ((A,n),(B,m)):
        for i in range(v):
            rows.append({i+j:P0 for j,P0 in enumerate(reversed(Z)) if P0})
    cur={0:Z[0]*0+1};cnt=0
    for j0,v in enumerate(rows):
        nxt={}
        for st,q in cur.items():
            for j,e in v.items():
                bit=1<<j
                if st&bit:continue
                st1=st|bit
                q1=mul(q,e)
                if (st>>(j+1)).bit_count()%2:q1=-q1
                nxt[st1]=nxt.get(st1,0)+q1
        cur={k:v for k,v in nxt.items() if v}
        print('exact determinant row',j0+1,'/',m+n,'nonzero minors',len(cur),flush=True)
    assert len(cur)==1
    return next(iter(cur.values()))
@lru_cache(None)
def exact():
    cuts,*_=pair_fast()
    A,Da=load01(cuts[0]);B,Db=load01(cuts[1])
    E=res_rect(A,B)
    vals={}
    for (i,j,k),v in E.to_dict().items():
        assert i==0
        vals[k]=(vals.get(k,0)+int(v)*pow(u0,j,p))%p
    R=uni(spec(cuts[0]).resultant(spec(cuts[1]),0))
    pol=nmod_poly([vals.get(k,0) for k in range(E.degrees()[2]+1)],p)
    assert E.degrees()==(0,2,398) and pol==R*(pow(int(Da),6,p)*pow(int(Db),4,p)%p)
    return E
