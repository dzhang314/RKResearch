"""Exact vertex criterion and rigorous numerical scalar minimax intervals."""
import json,gzip,math,time
from pathlib import Path
from scalar_profile import *
from bernstein import max_scalar,flo
ctx.prec=448
def read(fn):return json.load(gzip.open(fn,'rt'))
def mag(z):return [float(Q(x))for x in z]
def rec(z):
    p=z['p'];interval=z['coefficientType']!='rational'
    R={tuple(a['profile']):from_endpoints(a['bounds'])if interval else Q(a['bounds'][0])for a in z['coefficients']}
    R=clean(R)
    L=sum(map(abs,R.values()),arb(0)if interval else Q(0))
    V,mask=walsh(R,p,interval)
    ss=sign_consistency(R,p,interval)
    if not interval:
        assert (V==L)==(ss['status']=='compatible')
    if ss['status']=='compatible'and interval:assert L.overlaps(V)
    ans=max_scalar(R,p,V,mask,L,tol=1e-7,max_nodes=2048)
    ans.update(groupedL1=list(endpoints(L)),vertexValue=list(endpoints(V)),signWitness=ss,vertexMask=mask)
    a,b=map(Q,z['conventionalL1']);l,h=map(Q,ans['groupedL1']);v,w=map(Q,ans['vertexValue'])
    assert ans['upper']<=float(b)*(1+1e-12)+1e-300
    def quotient(x,y):return [flo(Q(x[0])/Q(y[1]),-1),flo(Q(x[1])/Q(y[0]),1)]if Q(y[0])>0 else None
    ans.update(groupL1FullL1Ratio=quotient((l,h),(a,b)),scalarFullL1Ratio=quotient((ans['lower'],ans['upper']),(a,b)),
        scalarGroupL1Ratio=quotient((ans['lower'],ans['upper']),(l,h)),
        vertexGroupL1Ratio=quotient((v,w),(l,h)))
    return ans
if __name__=='__main__':
    P=read('scalar-groups.json.gz');Z={}
    for key,z in P.items():
        t=time.monotonic();ans=rec(z);Z[key]=ans
        print(key,z['p'],len(z['coefficients']),ans['signWitness']['status'],
              'E/L1=',ans['scalarFullL1Ratio'],'Lgrp/L1=',ans['groupL1FullL1Ratio'],
              'E/Lgrp=',ans['scalarGroupL1Ratio'],'node=',ans['nodes'],'resolved=',ans['resolved'],
              'secs=',round(time.monotonic()-t,2),flush=True)
    with gzip.GzipFile('scalar-scores.json.gz','wb',mtime=0)as f:f.write(json.dumps(Z,sort_keys=True,separators=(',',':'),allow_nan=False).encode())
