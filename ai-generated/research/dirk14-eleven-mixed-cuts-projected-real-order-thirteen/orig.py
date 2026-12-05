from collections import Counter
from functools import lru_cache
from math import prod
from twotable import tr,sz,fact
from certgeo import check,dot,O,Z,nz

def rooted(c,b,a,detail=False):
    @lru_cache(None)
    def wt(t):
        q=[O]*len(b)
        for u in t:q=[v*w for v,w in zip(q,av(u))]
        return q
    @lru_cache(None)
    def av(t):return [dot(row,wt(t))for row in a]
    n=0;e=Z;bad=Counter();num=Counter()
    for size in range(1,15):
        for t in tr(size):
            err=dot(b,wt(t))-O/fact(t)
            if size<=13:check([err],'1e-40');n+=1;e=max(e,abs(err).upper())
            else:
                m=max(sz(x)for x in t);num[m]+=1
                if 0 not in err:bad[m]+=1
                if detail:print(t,err.str(14),sep='\t')
    assert n==20299 and sum(num.values())==32973
    print('original order-thirteen trees, total and maximum outward error',n,e.str(10))
    print('size-fourteen census, largest child: strictly nonzero / total')
    for m in sorted(num):print('  ',m,bad[m],num[m])
    assert bad[7]==0
    print('size-fourteen total separated, total trees',sum(bad.values()),sum(num.values()))
