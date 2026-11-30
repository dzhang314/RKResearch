"""Exact kappa=0 complementary reference-clock entrance and next test."""
from pathlib import Path
import sys
p=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(p/'erk12-off-one-two-pole-singular-lock'))
from singular_symbolic import C,e,q,X,B,J,D,poly,lcm,fmpz_poly
from singular_exception import int_poly,fibre,reshape,describe,fmpq_poly
d=q  # ordinary scalar d in this script
R=X*(X-e)
E=poly(J,d)
L=[sum(J[m]*d**(m-i-1)for m in range(i+1,6))for i in range(5)]
w=lcm(*range(1,6))
P=sum(w//(j+1)*v*(X**(j+1)-1)for j,v in enumerate(L))
M=[int_poly(R*P*(2*X-e)*X**j)for j in range(4)]
A=M[1]**2-M[0]*M[2];S=-M[1]*M[2]+M[0]*M[3]+e*A
def factorset():
    fs=E.factor()[1]
    fp=S.factor()[1]
    print('E; S factor degrees',[(a.degrees(),k)for a,k in fs],[(a.degrees(),k)for a,k in fp],flush=True)
    Ee=next(a for a,k in fs if a.degrees()[0]>0 and a.degrees()[1]>0)
    assert [(a.degrees(),k)for a,k in fs]==[((5,5,0),1)]
    assert [(a.degrees(),k)for a,k in fp]==[((15,8,0),1)]
    Ss=[a for a,k in fp if a.degrees()[0]>0 and a.degrees()[1]>0]
    for e0,k in fs+fp:
        if e0 not in [Ee,*Ss]:print('Small factor',e0,k,flush=True)
    return Ee,Ss
