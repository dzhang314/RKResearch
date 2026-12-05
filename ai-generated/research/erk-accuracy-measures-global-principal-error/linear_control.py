#!/usr/bin/env python3
"""Closed-form affine-flow check of the principal global magnitude."""
from pathlib import Path
import json,sys,math
import numpy as np
from scipy.linalg import expm
from global_jet import jac,polynomial_rows,Q,trees,fac,weights
H=Path(__file__).resolve().parent
def main(base):
    sys.path.insert(0,str(base));import problems as P,tables
    inv=tables.load();records=json.loads((H/'global-results.json').read_text());mx=0.
    for s in P.specs:
        if s['model']!='cascade':continue
        x=np.array([float(Q(v)) for v in s['y0']]);A=jac(polynomial_rows(s,P),x)
        for h,rec in records[s['key']].items():
            T=rec['T']
            for p in (5,6,7,8):
                chain=next(t for t in trees(p+1) if fac(t)==math.factorial(p+1))
                col=T*expm(T*A)@np.linalg.matrix_power(A,p+1)@x/math.factorial(p+1)
                norm=float(np.linalg.norm(col)/math.sqrt(len(x)))
                for n,m in inv.items():
                    if m['p']!=p:continue
                    r=abs(float(weights(m['tab'])(chain)*fac(chain)-1));actual=rec['orders'][str(p)]['principal_global_per_method'][n][0]
                    known=norm*r
                    if known==0:assert actual==0
                    else:mx=max(mx,abs(actual-known)/known)
    assert mx<1e-7,mx
    print('Closed-form affine global operator verified; max relative magnitude discrepancy',mx)
if __name__=='__main__':main(Path(sys.argv[1]).resolve())
