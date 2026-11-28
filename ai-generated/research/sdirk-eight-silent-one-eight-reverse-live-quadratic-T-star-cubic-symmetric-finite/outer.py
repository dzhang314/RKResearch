"""Controlled outer projections of the exact symmetric star pencil."""
from general import *
from flint import nmod_poly,nmod_mpoly_ctx,fmpz
from collections import defaultdict

PIV=((0,1,2),(1,2,3),(1,2,4),(1,2,5),(0,1,3),(0,1,4),(0,1,5),(0,3,4))
def coords(F):return tuple(F.degrees()[i] for i in (2,0,3))
def prim(pivs=PIV):
    M,Gu,Sn,*deps=build()
    M=divrows(M,Gu,Sn)
    F={}
    for I in pivs:
        P=minor(M,I)
        assert P
        W,ex=defl(P,Gu)
        print('source minor',I,coords(P),coords(W),dict((n,e) for n,e in zip(Sn,ex) if e),flush=True)
        F[I]=W
    now=monotonic()
    P={}
    for I in pivs[1:]:
        A=red(F[pivs[0]].resultant(F[I],3))
        assert A
        print('raw z-proj',I,coords(A),'elapsed',monotonic()-now,flush=True)
        B,ee=defl(A,Gu)
        print('kept z-proj',I,coords(B),dict((n,e) for n,e in zip(Sn,ee) if e),flush=True)
        P[I]=B
    return P,Gu,Sn,F,M,deps

def nmod_ab(A,N,p,u0):
    B=defaultdict(int)
    assert A.degrees()[3:]==(0,0)
    for (i,j,k,r,s),v in A.to_dict().items():
        a,b=int(v.numerator),int(v.denominator)
        B[i,k]=(B[i,k]+a*pow(b,-1,p)*pow(u0,j,p))%p
    return N.from_dict(B)
def asuni(A,p):
    assert A.degrees()[0]==0
    D=A.to_dict()
    return nmod_poly([int(D.get((0,k),0)) for k in range(A.degrees()[1]+1)],p)

def lower_estimates(P,Q):
    n,m=P.degrees()[0],Q.degrees()[0]
    pp=[coeff(P,0,i).degrees()[2] for i in range(n+1)]
    qq=[coeff(Q,0,j).degrees()[2] for j in range(m+1)]
    # Each Sylvester term has exactly m P entries, n Q entries and weighted
    # sum of the exponent indices m*n. Maximize that weighted degree by DP.
    dd={0:0}
    for C0,b in ((pp,m),(qq,n)):
        for _ in range(b):
            D={}
            for k,v in dd.items():
                for j,c in enumerate(C0):
                    if c<0 or k+j>m*n:continue
                    D[k+j]=max(D.get(k+j,-1),v+c)
            dd=D
    return n,m,dd[n*m],tuple(pp),tuple(qq)
