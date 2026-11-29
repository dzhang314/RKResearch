#!/usr/bin/env python3
"""Search every anchored twelve-site mesh with exactly one nonunit internal gap."""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from math import isqrt
from pathlib import Path
import json,runpy,sys

PREV=Path(__file__).resolve().parent.parent/'dirk12-twelve-scalar-one-thirteen-gap'
P=runpy.run_path(str(PREV/'check.py'))
outside,ratios,graphs,scalar_numerators,weights,fit_G,row_data,linear,live_trials,partials = (
    P[n] for n in ('outside','ratios','graphs','scalar_numerators','weights',
                   'fit_G','row_data','linear','live_trials','partials'))
L=27720
TARGET = {
    13:(12157200,1105200),17:(2515590,141946),19:(1597860,87454),23:(863775,38521),
    29:(306900,10682),31:(286110,9214),37:(76230,2242),41:(53460,1258),
    43:(39600,980),47:(29700,530),53:(9900,172),61:(1980,34),
    67:(2970,56),71:(14850,246),79:(990,6),131:(990,8)}

@cache
def nodal(p,mask):
    """The degree-11 integral at the eleven distinct residue labels."""
    assert mask.bit_count()==11 and mask&3==3
    poly=[1]
    while mask:
        b=mask&-mask; mask-=b; x=b.bit_length()-1
        poly=[-x*poly[0]]+[u-x*v for u,v in zip(poly,poly[1:])]+[poly[-1]]
    return sum(v*(L//(j+1)) for j,v in enumerate(poly))%p == 0

def census():
    nodes=ratios();edge,cliques=graphs(nodes)
    @cache
    def residue_bits(p):
        # Called only once a clique has truly been found. This asserts, rather
        # than presupposes, that *all* occurring outside cofactors are prime.
        assert p>12 and all(p%q for q in range(2,isqrt(p)+1)), p
        return [1<<(x.numerator*pow(x.denominator,-1,p)%p) for x in nodes]
    meshes,paid,C=Counter(),Counter(),Counter();live=[];silent=[]
    for i,x in enumerate(nodes):
        for j in range(i+1,len(nodes)):
            if (edge[i]>>j)&1:continue
            B=edge[i]&edge[j]
            if B.bit_count()<8:continue
            y=nodes[j]
            p=outside(y.numerator*x.denominator-x.numerator*y.denominator)
            info=None
            for ids in cliques(B,8):
                if info is None:
                    bits=residue_bits(p); assert bits[i]==bits[j]
                    base=3|bits[i];info=True
                meshes[p]+=1
                # Each common neighbor is separated from both bad endpoints
                # and the anchors; the clique separates its members. Their
                # distinct residue bits can thus be added with no carries.
                mask=base+sum(map(bits.__getitem__,ids))
                if not nodal(p,mask):continue
                paid[p]+=1
                if p==13:continue  # full fourth-row replay is in PREV
                X=(Q(0),Q(1),x,y,*(nodes[k] for k in ids))
                H=scalar_numerators(X)
                assert not H[2]%p and not H[3]%p
                C['confirmed paid']+=1
                if not H[1]:
                    C['zero terminal']+=1;continue
                V=[a//p if k in (2,3) else a for k,a in enumerate(H)]
                J=tuple(k for k in range(2,12) if H[k] and V[k]%outside(V[1])==0)
                if not J:continue
                C['first live']+=1
                Z=tuple(k for k in range(2,12) if not H[k])
                if Z:silent.append((X,J,Z))
                else:live_trials(X,H,J,C,live)
    stats={p:(n,paid[p]) for p,n in meshes.items()}
    assert stats==TARGET and (sum(meshes.values()),sum(paid.values()))==(17958105,1398549)
    print('all single-gap mesh and paid counts:', sorted(stats.items()))
    assert C=={'confirmed paid':293349,'first live':88,'live pairs':1489,'live triples':11912}
    assert len(live)==2 and len(silent)==14
    D=partials(C,live,silent)
    assert not D['live-surv'] and not D['silent-surv']
    for X,I,h,r in live:
        w=weights(X);G=fit_G(X,w,*I[:2],h)
        y=1-X[I[-1]]
        red=lambda v:v.numerator*pow(v.denominator,-1,17)%17
        assert all(not red(w[k]) for k in I[:2])
        assert (red(y),red(w[I[-1]]),red(G[I[-1]]))==(2,12,8)
        assert red(6*G[I[-1]]-w[I[-1]]*y**3)==3
        a,fixed=linear(*row_data((1,*I),X,w,G))
        assert len(fixed)==4 and Q(5,58344) in a and Q(-7,408) in a
        print('remaining rational ordering:',list(map(str,[X[k] for k in I])),
              'forced third row:',list(map(str,a)), 'residue 17:',3)
    print('No paid non-13 prefix survives the third proper physical row.')
    if len(sys.argv)>1:Path(sys.argv[1]).write_text(json.dumps(D,separators=(',',':'))+'\n')

if __name__=='__main__': census()
