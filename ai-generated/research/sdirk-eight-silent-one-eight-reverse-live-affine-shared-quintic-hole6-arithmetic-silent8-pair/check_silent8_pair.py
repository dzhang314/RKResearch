"""Exact new silent-eighth gate and independently paid actual ninth reads."""
from silent_model import *
from time import monotonic
import sys
from head_projections import mod2
from flint import nmod_mpoly_ctx

def prem(A,Q,i):
    d=Q.degrees()[i]
    c=coeff(Q,i,d)
    X=C.gens()[i]
    for k in range(A.degrees()[i],d-1,-1):
        A=red(c*A-coeff(A,i,k)*Q*X**(k-d))
    assert not A or A.degrees()[i]<d
    return A

def tails(E,H,missing):
    # y is reused here as the normalized actual terminal-nine gap u.
    p,u0,u1=missing
    x=1-g
    c=x-g*y
    gap=1+2*y-y*y
    h=lambda v:ev(H,v)
    h_c,h_x=h(c),h(x)
    f=divide(red((y-2)*h_c-(2*y+gap*(y-2))*h_x),y)
    assert f.degrees()[4]==4 and coeff(f,4,4)==red(H[4]*g**4)
    q=lambda v:red(p*v*v+u1*v+u0)
    qc=q(c)
    assert qc.degrees()[4]==2 and coeff(qc,4,2)==red(p*g*g)
    Ep=lambda v:ev([j*E[j] for j in range(1,len(E))],v)
    k=red(h_c*ev(E,c)*(2*p*c+u1)-h_x*Ep(x)*q(x))
    assert k.degrees()[4]==10
    return (qc,f,k)

def check(project=False):
    ts=monotonic()
    q,T,missing,data,guards=silent_model()
    E,H,M,N,J,G0,G1=data
    assert T.degrees()==(1,25,49,18,0)
    assert all(U.degrees()==(1,25,37,12,0) for U in missing)
    z=prem(T,q,3)
    # The actual q2 is nonzero. All regular s roots satisfy this affine remnant.
    initial=z.degrees()
    v,exps=strip(z,guards[-1][:4]+guards[-1][5:7])
    assert initial==(1,76,168,1,0) and exps==[23,0,2,0,0,0]
    assert v.degrees()==(1,70,139,1,0)
    if project:
        ga,Delta,nA=guards[-1][:3]
        a,b,c=[coeff(q,3,j) for j in range(3)]
        x,y=[coeff(v,3,j) for j in range(2)]
        norm=red(c*x*x-b*x*y+a*y*y)
        # Res(q,v)=70^17*gamma^22*nA^13 * Res(q,T).
        # Remove gamma^24*nA^2 from the latter, using exact source units.
        Out=divide(divide(norm,g**46),red(nA**15))/70**17
        assert Out.degrees()==(1,98,194,0,0)
        p=1009
        t0=next(k for k in range(p) if (2*k*k-1)%p==0)
        M2=nmod_mpoly_ctx.get(("r","gamma","s","y"),p,ordering="lex")
        fld=lambda A:mod2(A,p,t0,M2)
        qa,Ta,Z=map(fld,(q,T,Out))
        assert qa.degrees()[2]==2 and Ta.degrees()[2]==18
        assert Z.degrees()==(98,194,0,0)
        assert qa.resultant(Ta,2)==Z*fld(red(g**24*nA**2))
        print("exact guarded third (r,gamma)-cut",(98,194),"and independent reduced norm match at 1009",flush=True)
    print("signed determinant (r,gamma,s)=(25,49,18); true missing quadratic coefficient degrees (25,37,12)",flush=True)
    print("affine signed remainder",initial,"true guard powers",exps,"primitive",v.degrees(),flush=True)
    qlines=tails(E,H,missing)
    print("actual ninth quadratic/rear/endpoint degrees",[u.degrees()[4] for u in qlines],flush=True)
    print("exact determinant and rank-one reduction checked; no outer elimination or exclusion",
          round(monotonic()-ts,2),"sec",flush=True)

if __name__=="__main__":check("--project" in sys.argv[1:])
