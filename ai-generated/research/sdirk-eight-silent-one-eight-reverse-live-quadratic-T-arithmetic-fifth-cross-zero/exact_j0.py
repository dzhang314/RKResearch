"""Degree-85 exact projection with only original clock gaps removed."""
from small_parents import *
from flint import fmpz_mpoly_ctx
from math import lcm

Z=fmpz_mpoly_ctx.get(('w','v','u','g'),ordering='lex')
wz,vz,uz,gz=Z.gens()
Vz=vz*vz-2;Uz=uz**3-4*uz*uz-uz+2
Xz=wz**3-17*(8+3*vz)*wz*wz+17*(305+224*vz)*wz-17**2*(94+143*vz)

def zrows(P):
    a={}
    for (i,j,k,l,m),v in P.to_dict().items():
        a[(i,j,k,l,m)]=v/(2**i*17**m)
    den=lcm(*(int(v.denominator) for v in a.values()))
    R=[{} for _ in range(P.degrees()[3]+1)]
    for (i,j,k,l,m),v in a.items():
        d=den*v
        assert d.denominator==1
        R[l][m,i,j,k]=int(d.numerator)
    return [((Z.from_dict(F)%Xz)%Vz)%Uz for F in R],den

def resdet(A,B):
    m,n=len(A)-1,len(B)-1
    arr=[]
    for D,v in ((A,n),(B,m)):
        for i in range(v):arr.append({i+j:a for j,a in enumerate(reversed(D)) if a})
    z0=Z.constant(0);cur={0:Z.constant(1)}
    for row in arr:
        nb={}
        for v,b in cur.items():
            for j,a in row.items():
                k=1<<j
                if v&k:continue
                c=(((a*b)%Xz)%Vz)%Uz
                if (v>>(j+1)).bit_count()&1:c=-c
                nb[v|k]=nb.get(v|k,z0)+c
        cur={i:v for i,v in nb.items() if v}
    assert len(cur)==1
    return next(iter(cur.values()))

@lru_cache(None)
def exact():
    J,M,(A,B,B1),geo=parents()
    A0,B0,y,a,b,q,qq,c,x,hs=geo
    # Check the exact transformed s-cubic, including the leading normalization.
    j0=red(J*inv_constant(coeff(J,4,3)))
    C0=C.from_dict({(i,j,k,0,m):Q(v)*2**i*17**m/Q(17**3)
                    for (m,i,j,k),v in Xz.to_dict().items()})
    assert C0==j0
    W1,d1=zrows(A);W2,d2=zrows(B)
    F=resdet(W1,W2)
    assert F.degrees()[3]==85
    guards=(g,x-a,x-b,c-a,c-b,x-q,c-q)
    gg=(g**7)*(x-a)*(x-b)*(c-a)*(c-b)*(x-q)*(c-q)
    DD,dD=zrows(red(gg));assert len(DD)==1
    # Long division in gamma with a true nonzero leading coefficient over the finite coefficient algebra.
    def back(P):
        return C.from_dict({(i,j,k,0,m):a*2**i*17**m for (m,i,j,k),a in P.to_dict().items()})
    def reduce_s(F):
        fs,den=zrows(F)
        assert len(fs)==1
        return back(fs[0])/den
    def mul(U,V):
        return reduce_s(red(U*V))
    D0=back(DD[0]);G=back(F)
    d=D0.degrees()[2]
    E=coeff(D0,2,d)
    def invs(P):
        assert not P.degrees()[2] and not P.degrees()[3]
        esc=[(i,j,0,0,m) for i in range(2) for j in range(3) for m in range(3)]
        cols=[mul(P,C.from_dict({e:1})).to_dict() for e in esc]
        val=fmpq_mat([[a.get(e,0) for a in cols] for e in esc]).solve(fmpq_mat([[int(not any(e))] for e in esc]))
        X=C.from_dict({e:val[i,0] for i,e in enumerate(esc) if val[i,0]})
        assert mul(P,X)==1
        return X
    E0=invs(E)
    T0=zero
    while G and G.degrees()[2]>=d:
        n=G.degrees()[2]-d
        q0=mul(E0,coeff(G,2,n+d))*g**n
        T0+=q0;G=reduce_s(red(G-q0*D0))
    assert not G and T0.degrees()[2]==72 and mul(T0,D0)==back(F)
    print('exact arithmetic J=0 gamma85 = true gamma^7 (six gaps) · gamma72; exact quotient full',flush=True)
    return back(F),T0,(d1,d2,dD)

if __name__=='__main__':exact()
