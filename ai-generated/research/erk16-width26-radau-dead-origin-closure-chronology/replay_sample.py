from fractions import Fraction as Q
from itertools import combinations,permutations
D=1<<256
def up(a,b):
    return -((-a)//b)
def alg(t):
    return (((((((24310*t-91520)*t+140140)*t-112112)*t+50050)*t-12320)*t+1540)*t-80)*t+1
def const(x):
    q=Q(x)
    return q.numerator*D//q.denominator,up(q.numerator*D,q.denominator)
def root(a,b):
    a,b=Q(a,1000),Q(b,1000)
    assert alg(a)!=0 and alg(b)!=0
    sa=alg(a)>0
    assert sa != (alg(b)>0)
    for _ in range(205):
        c=(a+b)/2
        if (alg(c)>0)==sa:a=c
        else:b=c
    return const(a)[0],const(b)[1]
def add(u,v):
    return u[0]+v[0],u[1]+v[1]
def neg(u):
    return -u[1],-u[0]
def sub(u,v):
    return add(u,neg(v))
def mul(u,v):
    aa=tuple(x*y for x in u for y in v)
    return min(aa)//D,up(max(aa),D)
def scale(u,q):
    return mul(u,const(q))
def nonzero(u):
    return u[0]>0 or u[1]<0
def div(u,v):
    assert nonzero(v)
    return mul(u,(D*D//v[1],up(D*D,v[0])))
def mulfac(p,a,b):
    out=[const(0)]*(len(p)+1)
    for i,x in enumerate(p):
        out[i]=add(out[i],mul(x,b))
        out[i+1]=add(out[i+1],mul(x,a))
    return out

from itertools import combinations
from functools import lru_cache
nodes=[root(a,a+1) for a in (17,91,214,371,545,713,855,955)]
def peval(coefs,xx):
    out=const(0)
    for q in coefs:
        out=add(mul(out,xx),const(q))
    return out
K7=[peval([6435,-21021,27027,-17325,5775,-945,63,-1],a) for a in nodes]
def powers(a,n):
    out=const(1)
    for _ in range(n):out=mul(out,a)
    return out
@lru_cache(None)
def read(T,i,j):
    a=nodes[i]
    pol=[const(1)]
    for b in [const(0)]+[nodes[l] for l in T]:
        pol=mulfac(pol,a,neg(b))
    out=const(0)
    for k,v in enumerate(pol):
        out=add(out,scale(v,Q(1,k+j+1)))
    return mul(out,powers(a,j+1))
cnt=[0,0,0,0,0]
bad=[]
for k in range(2,7):
    for T in combinations(range(8),k):
        for i,j in combinations(T,2):
            cnt[k-2]+=1
            if not any(nonzero(sub(mul(K7[j],read(T,i,m)),mul(K7[i],read(T,j,m))))
                       for m in ((0,) if k==6 else (0,1))):
                bad.append((T,i,j))
print(cnt,'bad',len(bad));print(*bad[:20],sep='\n')
assert cnt==[28,168,420,560,420]
assert not bad,bad

def det3(M):
    s=const(0)
    for t in permutations(range(3)):
        v=const((-1)**sum(i>j for l,i in enumerate(t) for j in t[l+1:]))
        for i,j in enumerate(t):v=mul(v,M[i][j])
        s=add(s,v)
    return s
def read_unanchored(T,i):
    a=nodes[i];pol=[const(1)]
    for b in [nodes[l] for l in T]:
        pol=mulfac(pol,a,neg(b))
    out=const(0)
    for k,v in enumerate(pol):out=add(out,scale(v,Q(1,k+1)))
    return mul(out,a)
bad3=[];bad4=[];counts=[0,0]
for y in range(8):
    T=tuple(i for i in range(8) if i!=y)
    rows={i:[K7[i],mul(nodes[i],K7[i]),read_unanchored(T,i)] for i in T}
    dets={C:det3([rows[i] for i in C]) for C in combinations(T,3)}
    for C,v in dets.items():
        counts[0]+=1
        if not nonzero(v):bad3.append((y,C))
    for Q4 in combinations(T,4):
        counts[1]+=1
        if not any(nonzero(dets[C]) for C in combinations(Q4,3)):bad4.append((y,Q4))
print(counts,'failures',len(bad3),len(bad4),bad3[:8],bad4[:8])
assert counts==[280,280]
assert not bad3 and not bad4
