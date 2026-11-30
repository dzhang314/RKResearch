"""Exact polynomial chart for the degree-six Radau shared numerator."""
from pathlib import Path
import sys
p=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(p/'erk12-off-one-two-pole-singular-lock'))
from singular_symbolic import C,e,q,X,D as R5,poly,eps
from singular_exception import int_poly,fibre,reshape,describe,fmpq_poly
from flint import fmpz_poly
from math import comb
d=q
U=poly(R5,e)
J=[sum(R5[m]*e**(m-i-1)for m in range(i+1,6))for i in range(5)] # 462 times J4
assert J[-1]==462
F0=sum((60//(i-5))*sum(comb(j,i)*J[j]*d**(j-i)for j in range(i,5))*(X-d)**i for i in range(5))
A=eps(F0)
B=(1-d)**5*F0-A*(X-d)**5    # B / (delta A) is the desired degree-five P.
R=X*(X-e)
M=[int_poly(R*B*(2*X-e)*X**j)for j in range(4)]
Det=M[1]**2-M[0]*M[2];S=-M[1]*M[2]+M[0]*M[3]+e*Det

def relation(verbose=False):
    fs=S.factor();A0=A.factor()
    if verbose:
        print('S factors and A factors',[(p.degrees(),n)for p,n in fs[1]],[(p.degrees(),n)for p,n in A0[1]],flush=True)
    assert [(p.degrees(),n)for p,n in fs[1]]==[((13,8,0),1)]
    Sf=[p for p,n in fs[1]if p.degrees()[0]>0]
    for a,n in fs[1]:
        if a not in Sf:
            print('S only d factor',a,n,flush=True)
    rr=[]
    for s0 in Sf:
        r=U.resultant(s0,'e')
        rd=r.to_dict()
        f=fmpz_poly([rd.get((0,i,0),0)for i in range(r.degrees()[1]+1)])
        ff=f.factor()[1]
        if verbose:
            print('relative S-result factors',[(p.degree(),n)for p,n in ff],flush=True)
        for p,n in ff:
            if verbose and p.degree()<=5: print('small d factor',p,n,flush=True)
        rr.append((s0,ff))
    return rr

def singular():
    # On kappa=5 singular moment chart normalized q_s^2=7/15 and d=e(1-3 q_s)/2.
    c=e*(1-3*q)
    Bd=C.constant(0)
    for (i,m,k),v in B.terms():
        Bd+=v*e**i*c**m*2**(B.degrees()[1]-m)*X**k
    t=2*X-e
    gg=[int_poly(Bd*R*(t**m-(q*e)**(m-1)*t))for m in (2,3,4)]
    f=fibre([-7,0,15],[U,*gg])
    assert f==[fmpq_poly([1])]
    print('kappa=5 singular moment gcd in e over q_s^2=7/15:',describe(f),flush=True)

