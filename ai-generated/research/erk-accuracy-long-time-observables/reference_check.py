#!/usr/bin/env python3
"""Independent exact rational local Taylor-polynomial check, not a chaotic trajectory certificate."""
from prepare import BASE,Q,decimal
from balance import rhs_coeff,add
import json,subprocess
D=json.loads((BASE/'design.json').read_text())
def series(m,y,h,n):
    a=[tuple(y)]
    for k in range(n):a.append(tuple(h*v/(k+1)for v in rhs_coeff(m,a,k)))
    return tuple(sum(p[j]for p in a)for j in range(3))
def main():
    ans=[]
    for sp in D['chaotic']:
        m=sp['code']
        for h0 in sp['referenceHs']:
            h=Q(h0)
            for i,y0 in enumerate(sp['seeds'][:2]):
                y=list(map(Q,y0));r=series(m,y,h,16);v=series(m,y,h,24)
                cmd=[str(BASE/'reference-check'),str(m),decimal(h,64),*map(lambda x:decimal(x,64),y)]
                z=tuple(map(Q,subprocess.check_output(cmd,text=True).splitlines()))
                err=max(abs(a-b)for a,b in zip(r,z));c=max(abs(a-b)for a,b in zip(r,v))
                assert err< Q(1,10**16),(sp['id'],h0,i,str(err))
                ans.append(dict(model=sp['id'],h=h0,seed=i,longDoublePolynomialError=float(err),
                           exactDegree16vs24=float(c)))
    (BASE/'reference-local-checks.json').write_text(json.dumps(ans,sort_keys=True,indent=1)+'\n')
    print('max polynomial rounding',max(x['longDoublePolynomialError']for x in ans),'degree16vs24',max(x['exactDegree16vs24']for x in ans))
if __name__=='__main__':main()
