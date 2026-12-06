from functools import lru_cache
import sys
def generate(n, callback, ascending=False, count_prefixes=False):
    """Visit an ephemeral mutable weight array. Copying it costs O(n);
    the generator itself makes constant work per valid prefix edge."""
    assert n>=1
    # Persistent arrays shared by stack frames: O(n) words.
    w=[0]*n
    end=[0]*n
    last=[-1]*n
    skip=[-1]*n
    w[0]=end[0]=n
    nodes=1 if count_prefixes else 0
    def dfs(i,p,src,until):
        nonlocal nodes
        if i==n:
            assert p==-1 and src==-1
            callback(w)
            return
        assert p>=0 and end[p]>i
        prev=last[p]
        bound=end[p]-i
        if prev>=0:bound=min(bound,w[prev])
        if src>=0:
            assert src<i and until>i
            assert bound>=w[src], (w[:i],p,src,until,bound,w[src])
            bound=w[src]
        choices=range(1,bound+1) if ascending else range(bound,0,-1)
        for k in choices:
            if count_prefixes:nodes+=1
            w[i]=k
            end[i]=i+k
            last[i]=-1
            skip[i]=p if end[i]<end[p] else skip[p]
            last[p]=i
            if src>=0:
                if k==w[src] and i+1<until:
                    src2,until2=src+1,until
                else:src2,until2=-1,-1
            elif prev>=0 and k==w[prev] and k>1:
                src2,until2=prev+1,i+k
            else:src2,until2=-1,-1
            dfs(i+1,i if k>1 else skip[i],src2,until2)
            last[p]=prev
    if n==1:callback(w)
    else:dfs(1,0,-1,-1)
    return nodes
def bh(n):
    a=list(range(n))
    while True:
        yield tuple(a)
        p=next((i for i in range(n-1,0,-1) if a[i]>1),None)
        if p is None:return
        q=next(i for i in range(p-1,-1,-1) if a[i]==a[p]-1)
        for i in range(p,n):a[i]=a[i-(p-q)]
def decode(a):
    children=[[] for _ in a];stack=[0]
    for i,d in enumerate(a[1:],1):
        stack=stack[:d];children[stack[-1]].append(i);stack.append(i)
    def f(i):return tuple(f(k) for k in children[i])
    return f(0)
@lru_cache(None)
def wt(t):
    a=sorted((wt(u) for u in t),reverse=True)
    return (1+sum(x[0] for x in a),)+tuple(x for v in a for x in v)
if __name__ == "__main__":
 for n in range(1,int(sys.argv[1])+1):
    expected=sorted((wt(decode(a)) for a in bh(n)),reverse=True)
    actual=[]
    count=generate(n,lambda w: actual.append(tuple(w)),count_prefixes=True)
    assert actual==expected,(n,len(actual),len(expected))
    rev=[]
    count2=generate(n,lambda w:rev.append(tuple(w)),True,True)
    assert rev==expected[::-1] and count2==count
    # n=1 root is also leaf; no empty prefix counted. n>1 root never 1.
    tail=sum(1+next((k for k,x in enumerate(reversed(a)) if x>1),n) for a in actual)
    assert count==tail-(1 if n==1 else 0)
    print(n,len(actual),count,round(count/len(actual),6),flush=True)
    wt.cache_clear()
