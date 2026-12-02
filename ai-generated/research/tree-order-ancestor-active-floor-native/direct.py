#!/usr/bin/env python3
"""Independent integer controls: literal ordinary rooted-tree stages before/after removal."""
from random import Random

def make_trees(cap):
    trees=[()]
    grades=[1]
    for n in range(2,cap+1):
        old=len(trees);extend=[]
        def choose(rem,low,children):
            if not rem:extend.append(tuple(children));return
            for i in range(low,old):
                if grades[i]>rem:break
                choose(rem-grades[i],i,children+[i])
        choose(n-1,0,[])
        trees.extend(extend);grades.extend([n]*len(extend))
    assert [grades.count(i) for i in range(1,cap+1)]==[1,1,2,4,9,20,48,115,286][:cap]
    return trees

TREES=make_trees(9)
def evaluate(A,b):
    phi=[];attached=[];weights=[];n=len(b)
    for t in TREES:
        x=[1]*n
        for j in t:x=[v*w for v,w in zip(x,attached[j])]
        phi.append(x);attached.append([sum(v*w for v,w in zip(row,x)) for row in A])
        weights.append(sum(v*w for v,w in zip(b,x)))
    return phi,weights

def check():
    controls=0; omitted=0; silent=0; skip=0
    for n in range(2,13):
        for seed in range(5):
            rng=Random(2293*seed+79*n)
            # Alternate live and irrelevant coordinates: a deleted row can receive
            # arbitrary retained taps. Closure is reconstructed from the raw graph.
            jset={i for i in range(n) if (2*i+seed)%5 not in (0,1)}
            g=(-1)**seed
            A=[[g if i==j else (rng.choice([-2,-1,0,1,2]) if j<i and
               (i not in jset or j in jset) else 0) for j in range(n)] for i in range(n)]
            b=[rng.choice([-3,-1,1,2]) if i in jset and (i+seed)%3!=0 else 0 for i in range(n)]
            keep={i for i,w in enumerate(b) if w}
            for i in reversed(range(n)):
                if i in keep:keep.update(j for j in range(i) if A[i][j])
            J=sorted(keep)
            assert all(not b[j] for j in range(n) if j not in keep)
            assert all(not A[i][j] for i in keep for j in range(n) if j not in keep)
            full,out=evaluate(A,b)
            part,q=evaluate([[A[i][j] for j in J] for i in J],[b[i] for i in J])
            assert all(x==[y[i] for i in J] for x,y in zip(part,full))
            assert out==q
            omitted+=n-len(J);silent+=sum(not b[i] for i in J)
            skip+=sum(bool(A[i][j]) for i in J for j in J if i>j+1);controls+=1
    A=[[1,0,0],[1,1,0],[1,-1,1]];b=[1,0,-1]
    c=[sum(row) for row in A]
    assert c[0]==c[2] and b[0]+b[2]==0
    ac=[sum(v*w for v,w in zip(row,c)) for row in A]
    assert ac==[1,3,0] and sum(v*w for v,w in zip(b,ac))==1
    print(f'{controls} signed integer tableaux; 486 original unordered rooted trees each')
    print(f'{omitted} omitted stages; {silent} retained individually zero weights; {skip} retained chronological skip edges')
    print('retained physical stage evaluations and complete tested output series agree')
    print('pooled-cancellation counterexample: c1=c3=1, b1+b3=0, but b^T A c=1')

if __name__=='__main__':check()
