#!/usr/bin/env python3
"""Remaining true K(W4) top cut forces the first early-clock sum."""
from fractions import Fraction as Q
from itertools import permutations
from runpy import run_path
from pathlib import Path
from collections import Counter
import json
P=Path(__file__).resolve().parent
R=run_path(str(P/'symmetric-late.py')); poly,ymom,paid,eps=map(R.get,('poly','ymom','paid','epsnorm'))

def cut(C,c,d):
    f=tuple(poly((Q(0),*(x for x in C if x not in (c,d)))))
    A=[ymom(f,j) for j in range(3,6)]
    N={x:tuple(ymom((Q(0),*poly(a for a in C if a!=x)),j) for j in range(1,5)) for x in (c,d)}
    D={j:(N[d][j-1]/N[d][0]-N[c][j-1]/N[c][0])/(d-c) for j in (2,3,4)}
    assert D[2]==-1
    return A[1]/4+D[3]*A[0]/6,3*A[2]/10+D[4]*A[0]/6

def online():
    S=Counter()
    A=[]
    for m,C,co,E,K in R['banks'](0):
        assert all(E.values()); S["ordered first pairs"]+=20; S["unpaid strict shifted tap"]+=20-len(K)
        vals=set(); rec=[]
        p=(31,43) if C==tuple(map(Q,('-1/4','1/8','3/8','1/2','5/8','7/8','5/4'))) else (421,) if C==tuple(map(Q,('-1/8','1/8','3/8','1/2','5/8','7/8','9/8'))) else ()
        for (c,d),k in K.items():
            dd=(1-d)/2-k*E[c]/E[d]
            if not paid(dd):S['unpaid shifted late diagonal']+=1;continue
            v,u=cut(C,c,d)
            assert (v,u)==cut(C,d,c)
            if not v:
                if u:S['inconsistent e1']+=1; continue
                S['free e1']+=1; print('free e1',C,(c,d),flush=True);continue
            L=u/v
            if not paid(L):S['unpaid e1']+=1;continue
            if p:
                cond=lambda a,s: a.numerator*pow(a.denominator,-1,s)%s
                print('exception late pair',C[0],C[-1],c,d,'e1',L,'second residues',[(q,cond(Q(5,2)-L,q),[cond(x,q) for x in C if x!=Q(1,2)]) for q in p],flush=True)
            vals.add(L);rec.append([str(c),str(d),str(L)])
            S['paid e1']+=1
        print('late e1 candidates',C,'sum values',sorted(vals),flush=True)
        A.append(dict(C=list(map(str,C)),copy=list(map(str,co)),gates=rec))
    print('true paid cut enumeration',dict(S),flush=True)
    Path('shifted-paid-e1.json').write_text(json.dumps(A,separators=(',',':'))+'\n')
if __name__=='__main__':online()
