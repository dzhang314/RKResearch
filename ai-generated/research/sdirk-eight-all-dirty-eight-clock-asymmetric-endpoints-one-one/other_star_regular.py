#!/usr/bin/env python3
"""Two-clock factors in the front-star, other-visible-D rank-regular chart."""
from star_other import *
from check_other_star_rank import C2,split,hd
from functools import reduce

def rows_regular(lr):
    G,eq,gu,pairs=setup_other(lr)
    gs=[split(q) for q in gu if not deg(q)[2]]
    assert deg(G)[2]==1
    g0,g1=split(G),split(G,1)
    # All five new univariate-in-U guards come only from known true guards.
    gd=gs+[g1]
    def horner(P):
        z=C2.constant(0);pow=C2.constant(1)
        for k in range(deg(P)[2],-1,-1):
            z=-z*g0+pow*split(P,k);pow*=g1
        return z
    gd.extend(z for q in gu if deg(q)[2] and (z:=horner(q)))
    assert all(horner(q) for q in gu if deg(q)[2])
    E=[]
    for i,j,r in eq:
        if d0:=horner(r):E.append((str(i)+str(j),strip(d0,gd)))
    gha=[x for x in gd if deg(x)[1]==0]
    return G,eq,gu,E,gd,gha

if __name__=='__main__':
    import sys
    for lr in sys.argv[1:] or ('A2','A3','S'):
        _,_,_,E,gd,gh=rows_regular(lr)
        for tag,r in E:
            print(lr,tag,deg(r),'factors',[(deg(f),e) for f,e in r.factor()[1]],flush=True)
