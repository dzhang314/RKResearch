#!/usr/bin/env python3
"""Check the original local coefficient identities and all acyclic three-stage layouts."""
from itertools import permutations,product
import sympy as sp
def algebra():
    y,k,j,l,g,h,v,w=sp.symbols('y k j l g h v w',nonzero=True)
    def row(s,a):
        return sp.Matrix([[a*(k-s)/((k-y)*g),a*(s-y)/((k-y)*h)]])
    M=row(j,v).col_join(row(l,w));col=sp.Matrix([g,h]);times=sp.diag(y,k)
    assert (M*col-sp.Matrix([v,w])).applyfunc(sp.factor)==sp.zeros(2,1)
    assert (M*times*col-sp.Matrix([j*v,l*w])).applyfunc(sp.factor)==sp.zeros(2,1)
    assert sp.factor(M.det()-(l-j)*v*w/((k-y)*g*h))==0
    assert sp.factor(M[0,0]*M[1,1]/(M[0,1]*M[1,0])-(k-j)*(l-y)/((j-y)*(k-l)))==0
    print('original two moment rows, determinant and coefficient cross-ratio checked symbolically')
    # 11,12,13,14 submatrix; the source numerical charge vanishes through 10.
    z,q=sp.symbols('z q');raw=sp.zeros(4); cc=sp.diag(y,k,j,l)
    raw[1,0]=z;raw[2,0],raw[2,1]=M[0,0],M[0,1];raw[3,0],raw[3,1]=M[1,0],M[1,1]
    rg=raw*raw+raw*cc-cc*raw
    h0=sp.Matrix([g,h,q,q]);assert sp.expand((rg*h0)[1]-(y-k)*z*g)==0
    assert (rg*h0).subs(z,0).applyfunc(sp.factor)==sp.zeros(4,1)
    print('stage-12/13/14 commutator identities checked before/after the proved zero coefficient')
def layouts():
    pos=(10,11,12);all_edges=[(10,11),(10,12),(11,12)]
    def ordered(edges,order):
        rank={j:t for t,j in enumerate(order)}
        return all(rank[a]<rank[b] for a,b in edges)
    seen={}
    for bits in product([0,1],repeat=3):
        edges=[v for v,h in zip(all_edges,bits) if h]
        valid=[o for o in permutations(pos) if ordered(edges,o)]
        # Independent rows may be interchanged, and the adjoint late labels are not reordered.
        if len({o[0] for o in valid})>=3:state='three tenth roots'
        elif any((o[0],o[1]) in edges and (o[1],o[2]) in edges for o in valid):state='forbidden two-edge chain'
        elif any((o[0],o[1]) in edges and (o[1],o[2]) not in edges for o in valid):state='separate receivers'
        else:
            assert all((o[0],o[1]) not in edges and (o[0],o[2]) in edges and (o[1],o[2]) in edges for o in valid)
            state='two predecessors'
        seen[bits]=state
    assert list(seen.values()).count('three tenth roots')==1
    assert list(seen.values()).count('forbidden two-edge chain')==2
    assert list(seen.values()).count('separate receivers')==4
    assert list(seen.values()).count('two predecessors')==1
    print('all eight strict three-stage zero patterns checked: 1 antichain, 2 chains, 4 reorderable separate-receiver patterns, 1 two-predecessor pattern')
if __name__=='__main__':algebra();layouts()
