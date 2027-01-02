"""Check the path bound by exact rooted-tree expansion."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from random import Random

@lru_cache(None)
def trees(n):
    if n==1:return ((),)
    choices=[(k,t) for k in range(1,n) for t in trees(k)]
    def children(rem,i):
        if rem==0:
            yield ()
        for j in range(i,len(choices)):
            k,t=choices[j]
            if k>rem: break
            for rest in children(rem-k,j):
                yield (t,)+rest
    return tuple(children(n-1,0))

def structure(t):
    edges=[]
    depths=[]
    def visit(x,depth):
        i=len(depths);depths.append(depth)
        for child in x:
            j=visit(child,depth+1)
            edges.append((i,j))
        return i
    visit(t,0)
    return edges,depths

def weight(t,A,b):
    edges,depths=structure(t)
    total=absolute=positive=F(0)
    for ids in product(range(len(b)),repeat=len(depths)):
        factors=[b[ids[0]]]+[A[ids[u]][ids[v]] for u,v in edges]
        w=F(1)
        for z in factors:w*=z
        total+=w;absolute+=abs(w)
        if all(z>=0 for z in factors):positive+=w
    return total,absolute,positive

def tall_gap(A,b,p):
    v=[F(1)]*len(b);u=v[:]
    out=[]
    for _ in range(p):
        out.append(sum(abs(x)*y for x,y in zip(b,u))-sum(x*y for x,y in zip(b,v)))
        v=[sum(x*y for x,y in zip(row,v)) for row in A]
        u=[sum(abs(x)*y for x,y in zip(row,u)) for row in A]
    return out

def main():
    rng=Random(128)
    tests=0
    for a in range(48):
        s=1+a%3
        A=[[F(rng.randrange(-3,4),3) if a%3!=1 or i>j else F(0)
            for j in range(s)] for i in range(s)]
        b=[F(rng.randrange(-3,4),3) for _ in range(s)]
        if a%8==0:b=[abs(x) for x in b];A=[[abs(x) for x in row] for row in A]
        if a%8==1:b=[F(0)]*s
        K=max(sum(map(abs,row)) for row in A)
        d=tall_gap(A,b,6)
        assert all(x>=0 for x in d)
        for n in range(1,7):
            for t in trees(n):
                assert len(structure(t)[1])==n
                w,absw,posw=weight(t,A,b)
                bound=sum(K**(n-1-h)*d[h] for h in structure(t)[1])
                assert abs(w-posw)*2<=bound and 0<=absw-w<=bound
                if all(x==0 for x in d[:n]):assert absw==posw==w
                tests+=1
    print(tests,"exact rooted-tree expansion checks")

if __name__=="__main__":main()
