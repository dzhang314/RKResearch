"""Rank-safe actual silent-eighth quadratic reverse, genuine mixed quintic tail loss."""
from star_model import *

def divr(A,B,i=2):
    m=B.degrees()[i]
    bd=inv_constant(coeff(B,i,m))
    Y=C.gens()[i]
    D=zero
    while A and A.degrees()[i]>=m:
        n=A.degrees()[i]-m
        w=red(coeff(A,i,m+n)*bd)*Y**n
        D+=w;A=red(A-w*B)
    return D,A
def monic(A,i=2):
    if not A:return A
    return red(A*inv_constant(coeff(A,i,A.degrees()[i])))
def gcdg(A,B):
    while B:A,B=B,divr(A,B)[1]
    return monic(A)
def divide(A,B):
    e,v=divr(A,B);assert not v
    assert red(e*B)==A
    return e
def strip(A,groups):
    ex=[]
    for F in groups:
        j=0
        while A:
            Q,R=divr(A,F)
            if R:break
            assert red(Q*F)==A
            A=Q;j+=1
        ex.append(j)
    return A,tuple(ex)

@lru_cache(None)
def anchors(front):
    A,B,m=map(red,(2+2*t,2-2*t,zero) if front=='star' else (2+2*t,3+4*t,(1+6*t)/2))
    ha,hb=map(red,((A-1)/2,(B-1-m)/2))
    a,b=g*A,g*B
    x=1-g;c=red(x-g*u);d=red(2*c-x);k=red(1+2*u-u*u)
    H4=ev([red(v*inv_constant(red(-Q(4,3)+2*(A+B)-2*A*B))) for v in
            (A*B,-A-B-A*B,1+(A+B)/2,-Q(1,3))],s)
    return A,B,m,ha,hb,a,b,c,x,d,k,H4

@lru_cache(None)
def head(front):
    A,B,m,ha,hb,a,b,c,x,d,k,H4=anchors(front)
    aL=(x-a)*(c-a);bL=(x-b)*(c-b)
    ec=(c-a)*(c-b);ex=(x-a)*(x-b)
    S4=ev(L4,s);S3=ev(L3,s)
    pieces=(s*S4,-S4,S3)
    alpha=[];Z=[]
    for S in pieces:
        Sa,Sb,Sc,Sx=[at(S,4,v) for v in (a,b,c,x)]
        al=red(2*Sc*ex-k*Sx*ec)
        zz=red(ha*Sb*aL-hb*Sa*bL)
        U=red((b-s)*Sa*inv_constant(ha)+(s-a)*Sb*inv_constant(hb))
        assert red((x-c)*zz)==red(ha*hb*(at(U,4,c)*ex-at(U,4,x)*ec))
        alpha.append(al);Z.append(zz)
    # Cross product gives (normalizing coeff, rho, eta) up to scale.
    J=[red(alpha[i]*Z[j]-alpha[j]*Z[i]) for i,j in ((1,2),(2,0),(0,1))]
    G=gcdg(gcdg(J[0],J[1]),J[2])
    units=(g,x-a,x-b,c-a,c-b)
    G0,ex=strip(G,units)
    J0=[divide(v,G) for v in J]

    assert G.degrees()[2]==4 and G0 and G0.degrees()[2]==0
    assert ex==(0,1,1,1,1)
    assert [v.degrees()[2] for v in J]==[11,12,13]
    assert [v.degrees()[2] for v in J0]==[7,8,9]
    print(front,'alpha,Z degree',[[v.degrees()[2] for v in w] for w in (alpha,Z)],
         'minors', [v.degrees()[2] for v in J], 'their gcd',G.degrees()[2],
         'source unit exponents',ex,'rank loss',G0.degrees()[2],
         'reduced minors',[v.degrees()[2] for v in J0],flush=True)
    return tuple(alpha),tuple(Z),G0,tuple(J0)

if __name__=='__main__':
    for z in ('star','arithmetic'):head(z)
