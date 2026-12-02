"""Combinatorial audit of the exact one-large-child proof's source budget."""
from trees_live import size,graft_levels,part_levels
from collections import Counter

def audit(G):
    N=Counter()
    P=Counter()
    final=Counter()
    for ts in G(11):
        for root in ts:
            n=size(root)
            t=root
            ell=0
            entries=[]
            while True:
                a=[s for s in t if size(s)>=6]
                if not a:break
                assert len(a)==1
                u=a[0]
                m=size(t)-1-size(u)
                assert m>=0 and all(size(s)<=5 for s in t if s!=u)
                ell+=m+1
                entries.append((u,m,ell))
                t=u
            if not entries:continue
            N[n]+=1
            for i in range(len(entries)-1):
                (_,_,l),(_,m,_)=entries[i:i+2]
                assert m+l<=n-7<=4 and m+2+max(0,l-2)<=6
                P[l]+=1
            u,m,l=entries[-1]
            assert size(u)+l==n and max(map(size,u),default=0)<=5
            assert l<=5
            if l==5:
                assert size(u)==6 and n==11
                final[l]+=1
            else:
                assert size(u)-4+max(0,l-2)<=6
    return N,P,final
a,b=map(audit,(graft_levels,part_levels))
assert a==b
n,p,f=a
print('Independent whole-tree telescope budgets agree:',
      sorted(n.items()), sorted(p.items()), sorted(f.items()))
