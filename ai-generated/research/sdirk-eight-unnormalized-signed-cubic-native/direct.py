#!/usr/bin/env python3
"""Independent rational local checks on literal lower triangular physical matrices."""
from fractions import Fraction as F
from itertools import product

def mv(a,x): return [sum(i*j for i,j in zip(row,x)) for row in a]
def diag(x,y): return [i*j for i,j in zip(x,y)]
def combo(*xs): return [sum(t*v[j] for t,v in xs) for j in range(len(xs[0][1]))]
def transpose(a):return [list(v) for v in zip(*a)]
cases=zero_cases=departures=0
for g,t,w0,w1,w2,h,tap in product(map(F,(-2,3)),map(F,(-3,1,2)),map(F,(-1,2)),
                                  map(F,(-3,1)),map(F,(-2,0,3)),map(F,(-6,-1,2,4)),map(F,(-2,1))):
    # Reverse order of genuine physical rows. The earliest original row supplies the
    # three original row-sum remainders; it never affects these signed terminal reads.
    z=[w0,w1,w2,F(5)]
    m=[[F(0) for j in range(4)] for i in range(4)]
    m[1][0]=t*w1/w0;m[2][1]=tap;m[2][0]=(h*w2-tap*w1)/w0
    for j,f in enumerate((F(0),t,h)):
        m[3][j]=1-2*g-f-sum(m[i][j] for i in range(3))
    A=transpose(m)
    for j in range(4): A[j][j]+=g
    literal=[row[::-1] for row in A[::-1]]
    assert all(literal[i][j]==0 for i in range(4) for j in range(i+1,4))
    y=[1-c for c in reversed(mv(literal,[1]*4))]
    f=[s-g for s in y]; assert f[:3]==[0,t,h]
    N=lambda x:mv(m,x)
    H=lambda x:diag(f,x)
    D=lambda x:mv(transpose(A),x)
    Y=lambda x:diag(y,x)
    assert N(z)[:3]==H(z)[:3]
    d=combo((2,D(Y(z))),(-1,Y(Y(z))))
    assert d[0]==g*g*w0 and d[1]==(g*g+2*g*t-t*t)*w1
    for i in (0,1):
        assert g*g*H(d)[i]==(g*g+2*g*t-t*t)*N(d)[i]
    cube=combo((2,N(H(H(z)))),(-1,N(N(H(z)))),(-1,H(N(H(z)))))
    assert cube[:2]==[0,0] and cube[2]==tap*t*w1*(2*t-h)
    assert (cube[2]==0)==(h==2*t)
    cases+=1;zero_cases+=w2==0;departures+=cube[2]!=0
print('literal signed-terminal matrices:',cases,'silent tested receivers:',zero_cases)
print('off-law third-row controls:',departures,'signed-cubic zeros:',cases-departures)
print('unnormalized D1, both signed quadratic pivots and the two-height cubic residual: verified')
