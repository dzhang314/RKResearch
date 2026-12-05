#!/usr/bin/env python3
"""Finite-dimensional invariant Gaussian RMS on existing held-out losses."""
import json,math,statistics as st
from fractions import Fraction as F
from pathlib import Path
from collections import defaultdict
import numpy as np
from heldout import load4,load5,sign_matrix,static,META,domain,mean_nested
from gaussian_gram import evaluate,trees,fac,sym
B=Path(__file__).resolve().parent
GRAM=json.loads((B/'gaussian-grams.json').read_text())
def run(label,names,R,rows,n,rank):
    C=GRAM[str(n)]['coefficients'];assert GRAM[str(n)]['trees']==list(map(repr,trees(n)))
    E=np.array(R,float)/np.array([fac(t)*sym(t)for t in trees(n)])
    def score(d):
        G=evaluate(C,d);return np.einsum('ij,jk,ik->i',E,G,E)
    dims=(1,2,3,4,8,math.inf);sc={str(d):score(d)for d in dims}
    sc.update({k:v for k,v in static(R,n,rank).items() if k in ('relative_L1','relative_L2','conventional_L1','conventional_L2','recursive_RMS')})
    print(label,'minimum score per Gaussian reference dimension',{d:names[int(np.argmin(sc[str(d)]))]for d in dims},flush=True)
    result={}
    for div in (1,2):
        metrics=defaultdict(list);autonomous=defaultdict(list)
        for s in rows:
            actual=s['actual'][div];ii=np.triu_indices(len(names),1);T=sign_matrix(actual)[ii];ok=T!=0
            if not any(ok):continue
            dim=len(META[s['model']]['variables'])
            auto='nonautonomous' not in META[s['model']]['tags']
            ss=dict(sc)
            if auto:ss['actual-dimension']=score(dim)
            for k,v in ss.items():
                z=sign_matrix(v)[ii];r=float(((1+T[ok]*z[ok])/2).mean())
                rec={**s,'rank':r};metrics[k].append(rec)
                if auto:autonomous[k].append(rec)
        result[str(div)]={'all':{k:float(mean_nested(a,'rank'))for k,a in metrics.items() if k!='actual-dimension'},
                          'autonomous':{k:float(mean_nested(a,'rank'))for k,a in autonomous.items()}}
        print(' div',div,'domain-balanced rank',result[str(div)],flush=True)
    return {'scores':{k:list(map(float,v))for k,v in sc.items()},'ranks':result}
def extra():
    # Dimension corrections are not positive semidefinite individually.
    # Two order-five shapes with equal scalar outdegree profile have exact
    # equal elementary differentials in dimension1, but separate in dimension>=2.
    C=GRAM['5']['coefficients'];a,b=1,5
    assert C[a][a][4]==C[b][b][4]==0 and C[a][b][4]==48
    assert sum(C[a][a])+sum(C[b][b])-2*sum(C[a][b])==0
    vals=[C[a][a][k]+C[b][b][k]-2*C[a][b][k]for k in range(5)]
    print('e=(+1,-1) on grade5 shapes',GRAM['5']['trees'][a],GRAM['5']['trees'][b],
          'exact dimension polynomial',vals,'zero at d=1, positive limit, coefficient4 indefinite')
def main():
    extra()
    out={'ERK4':run('ERK4',*load4(),5),'ERK5-1/720':run('ERK5 1/720',*load5('1/720'),3),'ERK5-1/1000':run('ERK5 1/1000',*load5('1/1000'),3)}
    (B/'gaussian-test.json').write_text(json.dumps(out,separators=(',',':'),sort_keys=True)+'\n')
if __name__=='__main__':main()
