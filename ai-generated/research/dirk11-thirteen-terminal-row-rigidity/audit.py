"""Exact ranks of the actual rooted stage columns, at three clocks in each of ten primes."""
from math import prod
from pathlib import Path
import json

ROOT=Path(__file__).resolve().parent.parent
TOWER=ROOT/'dirk11-thirteen-k3-algebraic-tower'

def catalogue():
    # A tree is its sorted tuple of child indices; the order is 1+sum of child orders.
    trees=[()]; order=[1]; by=[[],[0]]
    for n in range(2,11):
        out=[]
        def gen(rem,first,seq):
            if not rem:
                out.append(tuple(seq));return
            for j in range(first,len(trees)):
                if order[j]>rem:break
                gen(rem-order[j],j,seq+[j])
        gen(n-1,0,[])
        by.append(list(range(len(trees),len(trees)+len(out))))
        trees.extend(out);order.extend([n]*len(out))
    assert [len(x) for x in by[1:]]==[1,1,2,4,9,20,48,115,286,719]
    return trees,by

trees,by=catalogue()
def audit(seed):
    p=seed['prime']; inv=lambda z:pow(z,-1,p)
    tn='p331-e256-tied.json' if p==331 else f'p{p}-e256.json'
    tab=json.loads((TOWER/'literals'/tn).read_text());A=[[v%p for v in r] for r in tab['A']]
    b=[z%p for z in tab['b']];c=[z%p for z in tab['c']];y=seed['y']%p
    gamma=c[4];z=(1-c[8])%p;X=[(1-v)*inv(z)%p for v in c]
    rawg=[(sum(A[j][i]*inv(z)*b[j]*X[j]**2 for j in range(13))-b[i]*X[i]**3*inv(3))%p
          for i in range(13)]
    assert rawg[1]==0
    def dot(u,v):return sum(a*h for a,h in zip(u,v))%p
    def mv(B,v):return [dot(r,v) for r in B]
    def stage(B):
        phi=[];acted=[]
        for kids in trees:
            v=[prod(acted[q][i] for q in kids)%p for i in range(13)]
            phi.append(v);acted.append(mv(B,v))
        return phi
    e=[int(i==1) for i in range(13)]
    q=[A[i][1]*inv(A[2][1])%p if i in (2,3,5,6,7) else 0 for i in range(13)]
    d=lambda t:(y*inv(2)+y*y*inv(6*(t-y)))%p
    l=lambda t:-y**3*inv(6*t*(t-y))%p
    vals=[]
    for t in (1,2,seed['x']%p):
        mat=[[(A[i][j]+gamma*q[i]*((d(t)-d(1))*(int(j==2)-int(j==0))+
                                   (l(t)-l(1))*(int(j==1)-int(j==0)))+
               gamma*(t-1)*inv(2)*e[i]*(int(j==1)+int(j==0)))%p for j in range(13)]
             for i in range(13)]
        nodes=[sum(r)%p for r in mat]
        phi=stage(mat); basis={}; ranks=[]
        def insert(v):
            v=v.copy()
            for i in sorted(basis):
                v=[(a-v[i]*w)%p for a,w in zip(v,basis[i])]
            i=next((i for i,z in enumerate(v) if z),None)
            if i is not None:basis[i]=[z*inv(v[i])%p for z in v]
        for ids in by[1:10]:
            for j in ids:insert(phi[j])
            ranks.append(len(basis))
        assert ranks==[1,2,3,5,7,9,11,12,13]
        assert all(dot(rawg,phi[j])==0 for ids in by[1:9] for j in ids)
        pure8=[pow(v,8,p) for v in nodes]
        pn=dot(rawg,pure8)
        actual=90*b[-1]*pn%p
        assert actual
        # A genuine nonzero terminal-row variation. All order <=9 stage
        # columns coincide; the single order-ten unary-on-bush witnesses failure.
        alt=[*mat[:-1],[(v+w)%p for v,w in zip(mat[-1],rawg)]]
        altphi=stage(alt)
        assert all(phi[j]==altphi[j] for ids in by[1:10] for j in ids)
        u9=trees.index((0,)*8);u10=trees.index((u9,))
        assert (90*(dot(b,altphi[u10])-dot(b,phi[u10])))%p==actual
        vals.append(actual)
    assert len(set(vals))==1
    print(f'{p}: ranks 1,2,3,5,7,9,11,12,13 at T=1,2,{seed["x"]%p}; '
          f'terminal order-ten unit {vals[0]}')

for seed in json.loads((TOWER/'scalars.json').read_text()):audit(seed)
