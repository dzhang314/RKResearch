"""Exact polynomial controls for the genuine alpha=0 tail."""
from head_loss import *
from itertools import combinations

@lru_cache(None)
def setup(front):
    A,B,mt,ha,hb,a,b,c,x,d,k,H4=anchors(front)
    _,_,_,(J0,J1,J2)=head(front)
    S=red((J0*s-J1)*ev(L4,s)+J2*ev(L3,s))
    Sa,Sb,Sc,Sx=[at(S,4,z) for z in (a,b,c,x)]
    E2=red((s-a)*(s-b))
    EC,EX=[at(E2,4,z) for z in (c,x)]
    U=red((b-s)*Sa*inv_constant(ha)+(s-a)*Sb*inv_constant(hb))
    UC,UX=[at(U,4,z) for z in (c,x)]
    assert red(UC*EX-UX*EC)==0 and red(2*Sc*EX-k*Sx*EC)==0
    omega=divide(UX,EX)
    F0=red(U-omega*E2)
    FM=red(k*Sx*E2)
    assert red(F0+omega*(s-c)*(s-x))==0
    assert at(FM,4,x)==red(k*Sx*EX) and at(FM,4,c)==red(2*Sc*EX)
    # Algebraic comparison on four true ordinary nodes, using only true S[e] units.
    E=(a,b,c,x)
    V=prod(E[j]-E[i] for i,j in combinations(range(4),2))
    D0=(red((b-a)*inv_constant(ha)),red((b-a)*inv_constant(hb)),2*r*EX,k*r*EX)
    vals=[-red(t*t*sf*ev(L4,z)) for t,sf,z in zip(D0,(Sa,Sb,Sc,Sx),E)]
    R=zero
    for i,e in enumerate(E):
        oth=[v for j,v in enumerate(E) if j!=i]
        DD=prod(s-v for v in oth)
        w=(-1)**(3-i)*prod(oth[j]-oth[h] for h,j in combinations(range(3),2))
        assert red(V-w*at(DD,4,e))==0
        R+=red(DD*w*vals[i])
    R=red(R)
    F=red(F0+r*FM)
    assert R.degrees()[3]==2 and not coeff(R,3,1)
    D=red(V*F*F*ev(L4,s)+S*R)
    assert all(not at(D,4,e) for e in E)
    KK=quo(D,prod(s-v for v in E),4)
    H=quo(red((b-a)*at(S,4,g*s)-at(F,4,g*s)*H4),red((s-A)*(s-B)),4)
    L=quo(red(V*(b-a)*at(F,4,g*s)*ev(L4,g*s)+H4*at(R,4,g*s)),red((s-A)*(s-B)),4)
    DM=D.derivative(4)
    W0=red(k*EX*at(DM,4,c)-2*EC*at(DM,4,x))
    groups=(g,x-a,x-b,c-a,c-b,Sx,Sc)
    def strip_poly(A):
        cnt=[]
        for f in groups:
            j=0
            while True:
                qs,rem=divr(A,f)
                if rem:break
                assert red(qs*f)==A
                A=qs;j+=1
            cnt.append(j)
        return A,tuple(cnt)
    gates=[strip_poly(w) for w in (W0,H,L,at(KK,4,g*s))]
    assert [(e,P.degrees()[2:]) for P,e in gates]==[
        ((3,2,2,2,2,0,0),(28,2,0)),
        ((2,0,0,0,0,0,0),(12,1,3)),
        ((4,1,1,1,1,0,0),(18,2,4)),
        ((3,1,1,1,1,0,0),(27,2,4))]
    print(front,'nominal fracs orig', [w.degrees()[2:] for w in (W0,H,L,at(KK,4,g*s))],
          'true unit exponents + deflated degrees',[(e,p.degrees()[2:]) for p,e in gates],flush=True)
    return tuple(a for a,_ in gates),(S,F,V,R,D,KK)
if __name__=='__main__':
    for f in ('star','arithmetic'): setup(f)
