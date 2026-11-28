from ordinal import *
from flint import nmod_mpoly_ctx,nmod_poly
from residue_tools import mod,factors
from collections import defaultdict
def sp(A,C,p,t0,u0):
    d=defaultdict(int)
    for (i,j,k,l,m),v in A.to_dict().items():
        d[(l,m,k)]=(d[l,m,k]+mod(Q(v),p)*pow(t0,i,p)*pow(u0,j,p))%p
    return C.from_dict(d)
def uni(A,p):
    assert A.degrees()[:2]==(0,0)
    d=A.to_dict()
    return nmod_poly([int(d.get((0,0,i),0)) for i in range(A.degrees()[2]+1)],p)
def matches(pols):
    ww=[max(int(g-r) for _,_,g,r,_ in f.to_dict()) for f in pols]
    return ww
def at_place(front,p,t0,u0):
    phys=ordinal(front)
    out=(*phys[:3],at(phys[3],4,g*s))
    C=nmod_mpoly_ctx.get(('theta','s','g'),p)
    ww=matches(out)
    VV=[sp(f,C,p,t0,u0) for f in out]
    TC=VV[0]
    assert ww==[17,9,18,24]
    D=[]
    for (i,j) in ((1,2),(1,3),(2,3)):
        V=VV[i].resultant(VV[j],1)
        A=uni(V.resultant(TC,0),p)
        G=out[i].degrees()[4]*ww[j]+out[j].degrees()[4]*ww[i]
        N=out[i].degrees()[4]*out[j].degrees()[3]+out[j].degrees()[4]*out[i].degrees()[3]
        print(front,'pair',i,j,'inner dim',V.degrees(),'outer',A.degree(),
              'nominal cap',3*G+(ww[0]+3)*N,flush=True)
        D.append(A)
    assert [a.degree() for a in D]==[610,724,1064]
    X=D[0].gcd(D[1]).gcd(D[2])
    return out,VV,D,X
