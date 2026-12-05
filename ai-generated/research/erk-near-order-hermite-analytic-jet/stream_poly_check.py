#!/usr/bin/env python3
"""Isolate streaming prefix reuse on the exact same frozen polynomial operation DAG."""
from run_analytic import *
import importlib.util
from newton_map import Program as OldProgram,run as old_run,opcount
spec=importlib.util.spec_from_file_location('old_limit',POLY/'limit_map.py')
old=importlib.util.module_from_spec(spec);spec.loader.exec_module(old)
class Wrap:
    def __init__(self,P):self.d=P.d;self.ops=P.ops;self.outputs=P.outputs
    def tape(self):return Tape(self)
def exact_stream(tab,P,y,t,h):
    A,b,ix,c=tab;d=P.d;z=Q(0);K=[];T=[]
    for i,row in enumerate(A):
        bi,off,k=ix[i]
        if not k:T.append(P.tape())
        base0=y if not k else (z,)*d
        V=tuple(x+h*v for x,v in zip(base0,lin(row,K,d,z)))
        K.append(T[bi].push(V,(t if not k else z)+h*c[i],False))
    return tuple(h*x for x in lin(b,K,d,z))
def main():
    models,cases=old.prep_cases();R=[];nexact=0
    for p in ORDERS:
        tab=limit_table(p);ot=old.limit_table(p);raw=table(p,4)
        for ci,c in enumerate(cases):
            P=Wrap(c['P']);y=c['y'];h=c['dt'];den=c['den'];d=c['d']
            case=dict(P=P,y=y,t=Q(0),h=h,den=den)
            a,st,work=eval_limit(tab,case,640);assert st=='ok'
            with G.context(precision=512):
                rr=cast(ot['algebra'],'algebra',G.mpfr)
                b=old_run(rr,'algebra',ot['ix'],c['P'],tuple(map(G.mpfr,y)),G.mpfr(h))
            b=tuple(map(Q,b));err=rel(a,b,den);assert err is None or err<-350,(p,ci,err)
            if ci==0 or (p<=8 and c['mi']==1 and c['qi']==0 and c['si']==0):
                x=exact_stream(tab,P,y,Q(0),h);z=old_run(ot['algebra'],'algebra',ot['ix'],c['P'],y,h,False)
                assert x==z,(p,c['mi']);nexact+=1
            assert work[1]==0
            prev=opcount(ot,'algebra',c['P']);rawOps=opcount(raw,'raw',c['P'])
            # No physical t input is used in this previously augmented polynomial panel.
            # The streaming implementation as written still counts two time-coordinate
            # operations per stage; report both the actual and optional adjusted counts.
            R.append(dict(p=p,model=c['mi'],state=c['qi'],step=c['si'],highDiff=err,
                          oldOps=prev,rawOps=rawOps,streamOps=work[0],streamOpsNoUnusedTime=work[0]-2*p))
    rows=[]
    med=lambda x:statistics.median(x)
    for p in ORDERS:
        z=[r for r in R if r['p']==p]
        rows.append(dict(p=p,n=len(z),streamOverOld=med(r['streamOps']/r['oldOps']for r in z),
                         streamOverRaw=med(r['streamOps']/r['rawOps']for r in z),
                         adjustedStreamOverRaw=med(r['streamOpsNoUnusedTime']/r['rawOps']for r in z),
                         highDifferenceMax=max(r['highDiff']for r in z if r['highDiff']is not None)))
    out=dict(exactRationalChecks=nexact,comparisons=len(R),rows=rows)
    (HERE/'poly-stream-control.json').write_text(json.dumps(out,sort_keys=True,indent=1)+'\n')
    print(out)
if __name__=='__main__':main()
