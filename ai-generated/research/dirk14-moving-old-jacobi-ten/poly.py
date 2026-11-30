"""Literal fourth-contact construction in the diffuse flag, typed rational/Arb."""
from math import prod

def ev(p,x):
    y=0
    for c in reversed(p): y=y*x+c
    return y
def cf(p,i):return p[i] if 0<=i<len(p) else 0
def add(p,q):return [cf(p,i)+cf(q,i) for i in range(max(len(p),len(q)))]
def sc(p,t):return [t*c for c in p]
def sub(p,q):return add(p,sc(q,-1))
def mul(p,q):return [sum(cf(p,j)*cf(q,i-j) for j in range(len(p))) for i in range(len(p)+len(q)-1)]
def J(p):return [0]+[c/(i+1) for i,c in enumerate(p)]
def hull(s):
    I=1+0*s[0]
    p=[I]
    for x in s:p=mul(p,[-x,I])
    return p
def card(s):
    return [sc(hull(s[:j]+s[j+1:]),(1+0*x)/prod(x-y for k,y in enumerate(s)if k!=j))
            for j,x in enumerate(s)]
def inter(xs,ys):
    P=[0]
    for y,p in zip(ys,card(xs)):P=add(P,sc(p,y))
    return P
def act(T,p):
    ans=[0]
    for q,t in zip(p,T):ans=add(ans,sc(t,q))
    return ans
def quot(p,q):
    rem=p[:];ans=[0]*(len(p)-len(q)+1)
    for i in reversed(range(len(ans))):
        ans[i]=rem[i+len(q)-1]/q[-1]
        for j,c in enumerate(q):rem[i+j]-=c*ans[i]
    return ans
def read(w,v):return sum(x*y for x,y in zip(w,v))
def scalar_row(xs,x,H,T,d):
    return [ev(J(p),x)+H*ev(act(T,p),x)-d*ev(p,x) for p in card(xs)]+[d]
