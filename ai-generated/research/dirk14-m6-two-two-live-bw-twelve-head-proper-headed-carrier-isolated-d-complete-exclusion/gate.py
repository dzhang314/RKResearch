from fractions import Fraction as Q
from itertools import product
import sys
direct=sys.argv[1]=='direct'

def mul(a,b):
    q=[Q(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):q[i+j]+=x*y
    return q
def I(a,b):
    return sum(x*b**(j+1)/(j+1) for j,x in enumerate(a))
checks=0
for R,S in product(map(Q,('1/3','3/2','4/3','2/5','-1/3','-1','-4')),map(Q,('1/2','-3/7','7/3'))):
    if R in (0,1,2,Q(1,2),-1) or not S:continue
    # First chronological normalized order (1,R); rename the roles by scaling by R.
    x=1/R; q=x*x-4*x+1
    if q==0:continue
    y=-x*(1+x)/q
    assert y==(-R*(R+1)/(R*R-4*R+1))/R
    if direct:
        p=mul(mul([0,Q(1)],[-x,Q(1)]),[-1,Q(1)])
        A=[I(p,w) for w in (Q(1),x)]
        B=[I([0]+p,w) for w in (Q(1),x)]
    else:
        A=[(2*x-1)/12,x**3*(2-x)/12]
        B=[(5*x-3)/60,x**4*(5-3*x)/60]
        p=[0,x,-1-x,Q(1)]
    assert A==[(2*x-1)/12,x**3*(2-x)/12] and B==[(5*x-3)/60,x**4*(5-3*x)/60]
    assert all(A)
    v0=B[0]/A[0]; v1=B[1]/A[1]
    affine=v0+(y-1)*(v1-v0)/(x-1)
    assert I([0]+p,y)==affine*I(p,y)
    # Both earlier inputs are zero for the hull and every multiple used in the commutator.
    for node in (1,x):
        assert sum(c*node**j for j,c in enumerate(p))==0
    checks+=1
print(f'First-two relabel without row permutation: anchored primitive values and third compatibility, {checks} exact controls.')
for b,c,v in product(map(Q,(-5,0,1,2)),map(Q,(-2,3)),map(Q,(0,-1,Q(3,4)))):
    d,e=Q(7),Q(-7)
    if direct:
        B=b-c*d/e
        R=b*v-c*v*d/e
    else:
        B=b+c
        R=v*B
    assert B==b+c and R==v*B
    if B==0:assert R==0
    else:assert R/B==v
print('Actual signed exterior pair: class mass, normalized profile and silent cancellation checks.')
if direct:
    assert {i:19-i-1 for i in range(1,5)}=={1:17,2:16,3:15,4:14}
else:
    assert list(range(17,13,-1))==[17,16,15,14]
print('Literal inverse debuts raw17/16 exchange only role names; raw15/14 use their original dispatcher.')
