"""Exact L1 saturation test for signed caterpillar supports."""
from collections import defaultdict
from itertools import product
from functools import lru_cache

@lru_cache(None)
def words(n):
    if n == 0: return ((),)
    return tuple((k,)+w for k in range(1,n+1) for w in words(n-k))

class SignedClasses:
    def __init__(self, words):
        self.parent={w:w for w in words}
        self.sign={w:1 for w in words}
    def find(self,w):
        p=self.parent[w]
        if p==w:return w,1
        r,s=self.find(p)
        self.parent[w]=r
        self.sign[w]*=s
        return r,self.sign[w]
    def merge(self,u,v,d):
        a,x=self.find(u); b,y=self.find(v)
        if a==b:
            if x*y!=d:raise ValueError("negative cycle")
            return False
        self.parent[a]=b;self.sign[a]=d*x*y
        return True
    def ratio(self,u,v):
        a,x=self.find(u);b,y=self.find(v)
        return x*y if a==b else None

def saturates(signs):
    if not signs:return True
    S=set(signs)
    suffixes={w[i:] for w in S for i in range(len(w)+1)}
    U=SignedClasses(suffixes)
    arcs=defaultdict(list)
    for w in sorted(suffixes):
        if w:arcs[w[0],sum(w[1:])].append(w[1:])
    top=min(S)
    try:
        for u in S:U.merge(top,u,signs[top]*signs[u])
        changed=True
        while changed:
            changed=False
            for (k,r),tails in arcs.items():
                for i,u in enumerate(tails):
                    for v in tails[i+1:]:
                        a,b=(k,)+u,(k,)+v
                        d=U.ratio(u,v)
                        if d is not None:changed|=U.merge(a,b,d)
                        d=U.ratio(a,b)
                        if d is not None:changed|=U.merge(u,v,d)
    except ValueError:return False
    return True

def edge_patterns(N):
    W=words(N);edges=[(i,j) for i in range(N) for j in range(i+1,N+1)]
    # Gauge fix all edges 0->internal vertex.
    free=[e for e in edges if not(e[0]==0 and e[1]<N)]
    paths=[]
    for w in W:
        i=0;path=[]
        for k in reversed(w):
            if (i,i+k) in free:path.append(free.index((i,i+k)))
            i+=k
        paths.append(path)
    def sign(bits,path):
        return (-1)**sum((bits>>j)&1 for j in path)
    return {tuple(sign(b,path) for path in paths) for b in range(1<<len(free))}

if __name__=='__main__':
    for N in range(1,6):
        W=words(N); E=edge_patterns(N)
        assert len(E)==2**(N*(N+1)//2-N+1)
        count=0
        for signs in product((-1,1),repeat=len(W)):
            actual=saturates(dict(zip(W,signs)))
            assert actual==(signs in E),(N,signs)
            count+=actual
        print(N+1,len(W),count,2**len(W),flush=True)
    # Optional exact audit of the previously frozen order-five panel.
    import sys
    if len(sys.argv)>1:
        import json
        from fractions import Fraction as F
        from tree_norm import tree_data,defects
        T,fact,_,_=tree_data(6)
        def word(t):
            if not t:return ()
            nonleaf=[u for u in t if u]
            if len(nonleaf)>1:return None
            if not nonleaf:return (len(t),)
            x=word(nonleaf[0])
            return None if x is None else (len(t),)+x
        S=json.load(open(sys.argv[1]))
        for k in ('BuRK65','HH5','HH5S','BS5','CK5','DP5','Fehlberg45',
                  'rkdp65.other','rkv65.other','dverk65.other'):
            t=S[k];A=[[F(v) for v in row[:i]]for i,row in enumerate(t['A'])]
            d=defects(A,list(map(F,t['b'])),T,fact,F)
            signs={word(t):1 if x>0 else -1 for t,x in d.items() if word(t) is not None and x}
            print(k,len(signs),saturates(signs))
