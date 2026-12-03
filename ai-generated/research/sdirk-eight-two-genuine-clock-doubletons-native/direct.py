"""Independent complete height-census control and small DAG oracle (stdlib only)."""
from itertools import combinations,combinations_with_replacement,product
n=8
count=markers=0;remaining=[]
for slack in range(3):
    for surplus in combinations_with_replacement(range(n),slack):
        rows=[1+surplus.count(i)for i in range(n)]
        flex=[j for j in range(1,7) if rows[j]>1]
        singles=set(range(1,7))-set(flex)
        assert len(singles)>=4
        count+=1
        for t in product((False,True),repeat=len(flex)):
            markers+=1
            split={j for j,yes in zip(flex,t) if yes}
            veto=any(not (split-{m}) and (set(range(1,7))-{m,e}).issubset(singles)
                     for m in range(1,7)for e in range(1,7)if e!=m)
            if not veto:
                assert len(split)==2 and all(rows[j]==1+(j in split)for j in range(8))
                remaining.append(tuple(sorted(split)))
assert sorted(remaining)==list(combinations(range(1,7),2))
print('eight-height occupied physical row budgets:',count,'interior clock-status variants:',markers)
print('unexcluded pairs of interior heights:',len(remaining),'all and only the ordered-by-height pairs in 1..6')
# Enumerate every strict 5-stage dependency graph and all nonempty support masks.
# The geometry of the faithful forward height is independent of coefficient
# cancellations. The second path oracle enumerates walks explicitly.
n=5;edges=list(combinations(range(n),2));pairs=slack=0
for mask in range(1<<len(edges)):
    pred=[[]for i in range(n)];succ=[[]for i in range(n)]
    for k,(i,j) in enumerate(edges):
        if mask>>k&1:pred[j].append(i);succ[i].append(j)
    incoming=[];paths=[]
    for i in range(n):
        incoming.append(max([0]+[incoming[j]+1 for j in pred[i]]))
        paths.append([(i,)]+[u+(i,)for j in pred[i] for u in paths[j]])
    for support in range(1,1<<n):
        true=[p for i in range(n) if support>>i&1 for p in paths[i]]
        actual=set(j for p in true for j in p);H=max(map(len,true))-1
        outgoing=[-1]*n
        for i in reversed(range(n)):
            z=[1+outgoing[j]for j in succ[i]if outgoing[j]>=0]
            if support>>i&1:z.append(0)
            outgoing[i]=max(z,default=-1)
        assert actual=={j for j in range(n)if outgoing[j]>=0}
        for i in actual:
            left=max(p.index(i)for p in true if i in p)
            right=max(len(p)-1-p.index(i)for p in true if i in p)
            assert left==incoming[i] and right==outgoing[i] and left+right<=H
        if any(incoming[i]<H-outgoing[i] for i in actual):slack+=1
        pairs+=1
print('literal five-stage DAG and individual-support cases:',pairs,'with noncomplementary heights at some live row:',slack)
