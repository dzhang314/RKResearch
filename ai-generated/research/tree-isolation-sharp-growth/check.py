from collections import Counter
from functools import lru_cache
from itertools import product
from math import comb, factorial, prod

P = 101
@lru_cache(None)
def size(t):
    return 1 + sum(map(size,t))
trees = {1:[()]}
for n in range(2,9):
    candidates = sorted(sum((trees[k] for k in range(1,n)),[]))
    def forests(left,start):
        if not left:
            yield ()
        else:
            for i in range(start,len(candidates)):
                t = candidates[i]
                if size(t)<=left:
                    for f in forests(left-size(t),i):
                        yield (t,)+f
    trees[n]=list(forests(n-1,0))
assert [len(trees[n]) for n in trees]==[1,1,2,4,9,20,48,115]
def build(t):
    rows=[{}]
    weights={():{0:1}}
    def add(u):
        if u in weights:return
        cs=Counter(u)
        for child in cs:add(child)
        types=list(cs)
        ms=list(cs.values())
        w={}
        denom=prod(factorial(m) for m in ms)
        for a in product(*(range(m+1) for m in ms)):
            k=0
            if any(a):
                r=Counter()
                for c,alpha in zip(types,a):
                    for j,v in weights[c].items():r[j]+=alpha*v
                k=len(rows);rows.append({j:v%P for j,v in r.items() if v%P})
            w[k]=(-1)**sum(m-x for m,x in zip(ms,a))*prod(comb(m,x) for m,x in zip(ms,a))*pow(denom,-1,P)%P
        weights[u]=w
    add(t)
    return rows,weights[t]
def verify(t, gamma):
    rows,w=build(t)
    @lru_cache(None)
    def phi(u):
        vals=[1]*len(rows)
        for child in u:
            v=phi(child)
            vals=[a*(gamma*v[i]+sum(x*v[j] for j,x in row.items()))%P for i,(a,row) in enumerate(zip(vals,rows))]
        return vals
    count=0
    for n in range(1,size(t)+1):
        for u in trees[n]:
            assert sum(v*phi(u)[i] for i,v in w.items())%P==int(u==t),(t,u,gamma)
            count+=1
    return len(rows),count
total=0; maxima=[]
for n in trees:
    maximum=0
    for t in trees[n]:
        for g in (0,1,-2):
            s,c=verify(t,g);maximum=max(maximum,s);total+=c
    maxima.append(maximum)
assert maxima==[1,2,3,5,7,9,11,15]
print('checks:',total)
print('maximum stages by order:',*maxima)
