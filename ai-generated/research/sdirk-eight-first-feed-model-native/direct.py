"""Literal actual-coordinate identity, verified even before imposing order.
A split penultimate height permits cancellation of all seven-edge products.
The matrix computation uses the original A, c and individual weights."""
from itertools import product

def act(A,v):
    return [sum(a*x for a,x in zip(row,v)) for row in A]

def power(A,k,v):
    for _ in range(k):
        v=act(A,v)
    return v

def dot(v,w): return sum(a*b for a,b in zip(v,w))
def check(g,t,s,b0,b1,prime=0):
    # Heights 0,1,2,3,4,5,6,6,7. The suffix permits opposite path masses;
    # the output can also be individually live well before the last stage.
    n=9;N=[[0]*n for _ in range(n)]
    N[1][0]=t;N[2][:2]=[2*t-s,s]
    N[3][:3]=[1,2,-1];N[4][:4]=[s,0,t,2];N[5][:5]=[0,1,0,-1,1]
    N[6][:6]=[g,s,0,1,0,1];N[7][:6]=[0,2,1,0,2,-1]
    N[8][:8]=[1,0,-1,s,0,t,b0,b1]
    b=[-1,2,0,1,-2,0,b0,b1,1];ones=[1]*n
    A=[[a+(g if i==j else 0) for j,a in enumerate(row)] for i,row in enumerate(N)]
    c=act(A,ones);h=[a-g for a in c];d=[2*z-y*y for y,z in zip(c,act(A,c))]
    x=c[1];kappa=d[1];nd=act(N,d);r=g*g*h[2]*d[2]-kappa*nd[2]
    nh=power(N,1,ones)
    W=40320*dot(b,power(N,5,[(ci-x)*hi for ci,hi in zip(c,nh)]))
    L=40320*dot(b,power(N,7,ones))
    B=g*g+2*g*t-t*t;coef=4*t*g*g-B*(2*g-t)
    J=(3*t-2*g)*g*g*W-coef*L
    assert x==g+t and h[2]==2*t and kappa==B and nh==h
    assert r==t*(s*coef-2*g*g*t*(3*t-2*g))
    assert s*W==2*t*L
    assert W*r+2*t*t*J==0
    if prime:
        return tuple(y%prime for y in (r,W,L,J,B,coef))
    return r,W,L,J,B,coef

if __name__=='__main__':
    n=zero=live=both=0
    for g,t,s,b0,b1 in product((-3,-2,-1,1,2,3),(-3,-2,-1,1,2,3),(-3,-2,-1,0,1,2,3),(-2,-1,1,2),(-2,-1,1,2)):
        r,W,L,J,B,c=check(g,t,s,b0,b1);n+=1
        zero+=not L;live+=bool(L);both+=not r
        if not r:assert not J
    assert live and zero and both
    print('literal nine-stage diagonal/tap/weight controls:',n)
    print('nonzero, zero seven-hop signed totals:',live,zero,'satisfied true second row cubic:',both)
    marks={k:0 for k in ('beta zero','coefficient zero','regular')}
    for p in (17,23):
        for t,s in product(range(1,p),range(p)):
            r,W,L,J,B,c=check(1,t,s,2,-1,p)
            if not r:assert not J
            marks['beta zero' if B==0 else 'coefficient zero' if c==0 else 'regular']+=1
    assert all(marks.values())
    print('finite arithmetic boundary checks only:',marks)
