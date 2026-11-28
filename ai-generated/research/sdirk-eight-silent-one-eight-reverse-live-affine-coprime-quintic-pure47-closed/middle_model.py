"""Pure quintic true five-ordinary-peg stem for actual silent 4–7."""
from pure5_model import *
from itertools import permutations
from functools import lru_cache

def hrow(vs,N):
    H=[one]+[zero]*N
    for a in vs:
        for j in range(1,N+1):
            H[j]=red(H[j]+a*H[j-1])
    return H

def D5(rows):
    z=zero
    for a in permutations(range(5)):
        q=one
        for i,j in enumerate(a):
            q=red(q*rows[i][j])
        v=(-1)**sum(a[i]>a[j] for i in range(5) for j in range(i+1,5))
        z+=v*q
    return z

@lru_cache(None)
def middle(front,rear):
    F,_,Q4,guards,(A,B,Q0,Q1)=model(front,rear,2)
    x=1-g;c=x-g*u;k=1+2*u-u*u
    d=x-g*(2-u) if rear=='star' else x-2*g*u
    L=ev(L5,s)
    P=red(-30*Q1**2*ev(L2,s)-140*(2*Q0*Q1+Q1**2)*ev(L3,s)
           -(630*(Q0+Q1/2)**2+40*Q1**2)*ev(L4,s))
    ff=(L,s*L,s*s*L,P,s**3*L)
    Z=(g*A,g*B,d,c,x)
    rows=[]
    for i in range(5):
        h=hrow(Z[:i+1],8-i)
        rows.append([red(sum(coef(f,3,j+i)*h0 for j,h0 in enumerate(h))) for f in ff])
    N=D5(rows)
    assert N.degrees()[1:]==(32,8,0)
    # A genuine physical x/c comparison for z=gamma*s, used only at silent 4.
    G=monodiv(red((x-g*s)*ev(L5,c)*(Q0+Q1*x)-k*(c-g*s)*ev(L5,x)*(Q0+Q1*c)),u,2)
    la,lb=guards[1:3]
    full=N
    N=divide(full,red(la*lb))
    assert N and N.degrees()[1:]==(22,8,0) and red(N*la*lb)==full
    return F,N,Q4,G,(A,B,Q0,Q1),guards
