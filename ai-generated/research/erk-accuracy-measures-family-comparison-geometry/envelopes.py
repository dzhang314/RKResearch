#!/usr/bin/env python3
"""Coordinate-invariant reference-panel hull and robust envelope transfer.

L-infinity distance is the additive uniform loss-prediction error over methods.
Primal and independently feasible dual bounds checked per held-out state.
"""
from pathlib import Path
import json,math,statistics as st
import numpy as np
from scipy.optimize import linprog
from heldout import load4,load5,prepare,static,trainscores,mean_nested
B=Path(__file__).resolve().parent
def distance(P,x):
    P=np.array(P,float);x=np.asarray(x,float);N,d=P.shape
    sol=linprog(np.r_[np.zeros(N),1.],A_ub=np.block([[P.T,-np.ones((d,1))],[-P.T,-np.ones((d,1))]]),
        b_ub=np.r_[x,-x],A_eq=np.r_[np.ones(N),0.][None,:],b_eq=[1.],bounds=[(0,None)]*(N+1),method='highs')
    assert sol.success,sol.message
    w=np.maximum(sol.x[:-1],0);w/=sum(w);upper=float(np.max(abs(w@P-x)))
    # Independent support-hyperplane dual: v=v+−v−, ||v||1<=1.
    sol=linprog(np.r_[-x,x,1.],A_ub=np.vstack([np.c_[P,-P,-np.ones(N)],np.r_[np.ones(2*d),0.]]),
        b_ub=np.r_[np.zeros(N),1.],bounds=[(0,None)]*(2*d)+[(None,None)],method='highs')
    assert sol.success,sol.message
    v=sol.x[:d]-sol.x[d:2*d];v/=max(1.,sum(abs(v)));lower=max(0.,float(v@x-max(P@v)))
    assert lower<=upper+1e-8 and upper-lower<2e-7,(upper,lower)
    return upper,max(0.,upper-lower)
def run(label,names,R,raw,n,rank):
    rows,zero,ties=prepare(raw,R);dom=sorted(set(r['domain']for r in rows));S=static(R,n,rank);results=[];sel=[]
    for d in dom:
        tr=[r for r in rows if r['domain']!=d];te=[r for r in rows if r['domain']==d];P=np.array([r['panel']for r in tr]);worst=P.max(axis=0)
        sc=trainscores(tr,S);keys=('panel_mean','panel_worst','regret_worst','family_leverage')
        idx={k:int(np.argmin(sc[k]))for k in keys};test={k:[]for k in keys};act={k:[]for k in keys}
        for r in te:
            x=r['panel'];delta,gap=distance(P,x);excess=max(0.,float(max(x-worst)))
            assert excess<=delta+1e-8
            y=r['actual'][2];y=y/y.mean()
            results.append(dict(model=r['model'],domain=d,state=r['state'],distance=delta,dualGap=gap,
                                principalEnvelopeExcess=excess,actualEnvelopeExcess=max(0.,float(max(y-worst)))))
            for k,i in idx.items():test[k].append(float(x[i]-min(x)));act[k].append(float(y[i]-min(y)))
        sel.append(dict(domain=d,selected={k:names[i]for k,i in idx.items()},
                        worstPrincipalRegret={k:max(v)for k,v in test.items()},worstActualFineRegret={k:max(v)for k,v in act.items()}))
    vals=[x['distance']for x in results];g=max(x['dualGap']for x in results)
    print(label,'states',len(vals),'Linf hull gap quantiles',np.quantile(vals,[0,.5,.9,1]).tolist(),'numerically in hull',sum(x<1e-8 for x in vals),'max dual gap',g,flush=True)
    print('  max principal envelope exceed',max(x['principalEnvelopeExcess']for x in results),'max actual fine envelope exceed',max(x['actualEnvelopeExcess']for x in results),flush=True)
    report={}
    for k in sel[0]['selected']:
        q=[r['worstPrincipalRegret'][k]for r in sel];v=[r['worstActualFineRegret'][k]for r in sel]
        report[k]=[max(q),float(st.mean(q)),max(v),float(st.mean(v))]
    print('  selected worst regrets max/mean domain principal, actual',report,flush=True)
    return {'results':results,'selected':sel,'regretSummary':report}
def main():
    out={'ERK4':run('ERK4',*load4(),5),'ERK5-1/720':run('ERK5 1/720',*load5('1/720'),3),'ERK5-1/1000':run('ERK5 1/1000',*load5('1/1000'),3)}
    (B/'envelopes.json').write_text(json.dumps(out,separators=(',',':'),sort_keys=True)+'\n')
if __name__=='__main__':main()
