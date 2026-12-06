from fractions import Fraction as F
from itertools import product
from random import Random
from collections import Counter,defaultdict
from functools import lru_cache
R=Random(603)
@lru_cache(None)
def trees(n):
    if n==1:return ((),)
    pool=sorted([t for i in range(1,n) for t in trees(i)],key=lambda t:(size(t),t))
    def go(rem,k):
        if not rem:yield ();return
        for i in range(k,len(pool)):
            t=pool[i]
            if size(t)>rem:break
            for f in go(rem-size(t),i):yield (t,)+f
    return tuple(go(n-1,0))
@lru_cache(None)
def size(t):return 1+sum(map(size,t))
def graph(t):
    E=[];depth=[]
    def go(u,i,d):
        if not u:depth.append(d)
        for v in u:
            j=len(E)+1;E.append((i,j));go(v,j,d+1)
    go(t,0,0);return E,depth
def weights(t,A,b):
    E,depth=graph(t);g=defaultdict(F);H=F(0);s=len(b)
    for labels in product(range(s),repeat=size(t)):
        factors=[(('b',labels[0]),b[labels[0]])]+[(('a',labels[i],labels[j]),A[labels[i]][labels[j]]) for i,j in E]
        w=F(1)
        for k,v in factors:w*=v
        for k,v in factors:g[k]+=w
        if any(v<0 for k,v in factors):H+=abs(w)
    return H,sum(max(-v,0) for v in g.values()),depth
count=0
for case in range(30):
    s=3
    A=[[F(R.randint(-3,3),R.randint(1,4)) if case%2 or i>j else F(0) for j in range(s)] for i in range(s)]
    b=[F(R.randint(-3,3),R.randint(1,4)) for i in range(s)]
    M=max(sum(map(abs,r)) for r in A)
    H=[];D=[];chain=()
    for r in range(6):
        h,d,_=weights(chain,A,b);H.append(h);D.append(d)
        assert h==d if not r else h<=(r+1)*M*H[r-1]+d
        assert h<=sum(F(__import__('math').factorial(r+1),__import__('math').factorial(j+1))*M**(r-j)*D[j] for j in range(r+1))
        chain=(chain,)
    for n in range(1,7):
        for t in trees(n):
            h,d,depth=weights(t,A,b)
            u=sum(M**(n-1-r)*H[r] for r in depth)
            assert h<=u and d<=n*u
            count+=1
print('PASS',count,'tree/location exact checks, 180 chain recurrence checks')
