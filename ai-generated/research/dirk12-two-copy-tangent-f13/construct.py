#!/usr/bin/env python3
"""Actual two-copy ordinary DIRK order-12 checks for non-reflected old families."""
from fractions import Fraction as Q
from itertools import permutations
from collections import Counter
from pathlib import Path
from runpy import run_path
from functools import lru_cache
import json,sys
BASE=Path(__file__).parent.parent
if not (BASE/'dirk12-two-copy-old-prefix-classification').is_dir():
    sys.path.insert(0, str(Path(__file__).resolve().parent))
else:
    sys.path.insert(0, str(BASE/'dirk12-two-copy-old-prefix-classification'))
from tangent import rmod,prefix,ratios
P=Path(sys.argv[1]) if len(sys.argv)>1 else BASE/'dirk12-two-copy-eleven-scalar-control'/'construct-F13.py'
O=run_path(str(P))
p=O['p']; assert p==13
shapes=(((3,4,5,7,9,12),(2,10,11)),((3,5,7,8,10,11),(4,6,9)))
def build(c0,A0,z,u):
    c0=tuple(z*x%p for x in c0); c=(*c0,u)
    c0=tuple(c[i] for i in (0,5,6,7,8,9))
    if len(set(c0))!=6:return None
    G=(0,5,6,7,8,9)
    A=[[z*x%p for x in v]+[0] for v in A0]
    L=O['card'](c0)
    A.append([O['val'](O['IP'](L[c[i]]),u) if i in G else 0 for i in range(10)])
    V=O['co_trees'](A,7)
    F=[]
    for n,d,b,_ in V:
        if n<=6:
            if any(b[j]!=n*O['inv'](d)*pow(c[j],n-1,p)%p for j in G):
                return None
        else:
            f=[-sum(b[j]*L[c[j]][k] for j in G)%p for k in range(6)]+[n*O['inv'](d)%p]
            if O['val'](f,z) or O['val'](f,u):return None
            F.append(f)
    Q,S=O['rref_dims'](F,7)
    if len(S)!=3:return None
    return A,c,G,L,Q[:3]
def census(norm):
    c0,A0=norm;count=Counter(); res=[]
    for i,(C,H) in enumerate(shapes):
        W=tuple(sorted((0,1,*C,*H)))
        for z,u in permutations(C,2):
            bank=build(c0,A0,z,u)
            if bank is None:continue
            count['actual old runs']+=1
            for g,k,c,d in permutations(x for x in C if x not in (z,u)):
                count['chronology']+=1
                try:X=O['fit'](W,C,H,(g,k,c,d),z,u,bank)
                except ValueError:continue
                if X is not None:
                    count['actual full mixed']+=1;res.append((i,z,u,g,k,c,d,X))
    return dict(count),res
def image(B):
    c,A=B
    return tuple(rmod(x,13) for x in c),tuple(tuple(rmod(x,13) for x in v) for v in A)
if __name__=='__main__':
    seen=set()
    for a in (Q(15),):
        st=prefix(a)
        if st is None:continue
        try:y=image(st)
        except ValueError:continue
        if y in seen:continue
        seen.add(y)
        cnt,res=census(y)
        print('a=',a,'ratios',tuple(rmod(x,13) for x in ratios(a)[1:]),'old/mixed counts',cnt,flush=True)
        if not res:continue
        i,z,u,g,k,c,d,(A,b)=res[0]
        V=O['co_trees'](A,12)
        assert all(O['dot'](b,v)*d%p==1 for n,d,v,_ in V)
        print('actual width-18 tangent witness',a,i,z,u,g,k,c,d,len(V),flush=True)
        Path('tangent-f13-tableau18.json').write_text(json.dumps(dict(p=13,order=12,A=A,b=b),separators=(',',':'))+'\n')
        break
