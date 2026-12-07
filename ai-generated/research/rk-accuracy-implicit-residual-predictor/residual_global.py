#!/usr/bin/env python3
"""Propagation of the a posteriori signed native arithmetic predictor."""
from pathlib import Path
import sys,json,hashlib
from itertools import product,combinations
from collections import Counter,defaultdict
import residual_predict as R
import rotating_global as B
from rotating_global import I,Q,isum,idot,iv,av,sv,norm
PRED=R.PRED+('actual_local',)

def trajectory(A,M,C,nstep,q,policy):
    H=Q(1,2);h=H/nstep;y=B.Y0[:];eta=C[4]
    actual=[I(0),I(0)];pred={k:[I(0),I(0)] for k in PRED};unsigned={k:I(0) for k in PRED}
    checks=Counter();stops=Counter();failure=defaultdict(int);nlocal=0;local_rel=defaultdict(list)
    for j in range(nstep):
        tv=j*h;t1=tv+h;Dq,key=B.get_damping(M,C,tv,h,q)
        if eta:b,Y0,_,_,_=B.certify(M,Dq,y,eta,h)
        else:b,_=B.local_linear(M,Dq,h,key,y);Y0=None
        y1,Y,st,it,nw,nr=B.native_step(M,C,tv,h,y,q,policy)
        stages,ar,_,rnorm,_=R.exact_prediction(M,C,Dq,y,Y,nw,nr,h,Y0,checks)
        d=sv(list(map(I,y1)),b);nlocal+=1
        et,J=B.flow(C,t1,H,list(map(I,y1)),True);ef=B.flow(C,t1,H,b)
        transported=sv(et,ef);actual=av(actual,transported)
        vals={'oracle':ar[policy],'actual_local':d}
        for k,extra in zip(R.PRED[:4],(0,8,16,32)):
            try:_,v=R.practical_prediction(M,C,tv,h,y,Y,nw,nr,q+extra);vals[k]=v[policy]
            except (ArithmeticError,OverflowError,ZeroDivisionError) as e:failure[k]+=1
        for k,v in vals.items():
            pred[k]=av(pred[k],iv(J,v));unsigned[k]=unsigned[k]+norm(v)
            local_rel[k].append(R.rel(v,d))
        if not eta:
            assert all(a.overlap(b) for a,b in zip(vals['oracle'],d));checks['linear_local_exact']+=1
            assert all(a.overlap(b) for a,b in zip(iv(J,d),transported));checks['linear_transport_exact']+=1
        y=y1;stops[st]+=1;stops['iterations']+=it
    a=dict(method=A['name'],N=A['N'],p=A['p'],base=C[0],eta=eta,steps=nstep,q=q,policy=policy,
           actual=B.magnitude(actual),actual_box=B.box(norm(actual)),native_end=list(map(str,y)),checks=dict(checks),
           stops=dict(stops),predictor_failures=dict(failure),steps_evaluated=nlocal,predictions={})
    for k,v in pred.items():
        if failure[k]:continue
        a['predictions'][k]=dict(global_flags=R.relflags(v,actual),global_norm=B.magnitude(v),global_box=B.box(norm(v)),unsigned=float(unsigned[k].mid()),unsigned_box=B.box(unsigned[k]),
                                 local_rel=R.safe_stats(local_rel[k]),unresolved_local=sum(z is None for z in local_rel[k]))
    return a

def summary(rows,fails):
    checks=Counter();stops=Counter();predfails=Counter()
    for r in rows:checks.update(r['checks']);stops.update(r['stops']);predfails.update(r['predictor_failures'])
    groups=defaultdict(list);rank=defaultdict(Counter)
    for r in rows:groups[(r['N'],r['base'],r['eta'],r['steps'],r['q'],r['policy'])].append(r)
    for _,ls in groups.items():
        for a,b in combinations(ls,2):
            t=B.cm_box(a['actual_box'],b['actual_box'])
            if t not in ('smaller','larger'):continue
            for p in PRED:
                if p not in a['predictions'] or p not in b['predictions']:continue
                for m,box in (('signed','global_box'),('unsigned','unsigned_box')):
                    z=B.cm_box(a['predictions'][p][box],b['predictions'][p][box])
                    for label in ('all','eta'+str(a['eta']),a['base'],'q'+str(a['q']),a['policy'])+(('same-order',) if a['p']==b['p'] else ()):
                        rank['/'.join((label,p,m))][('concordant' if z==t else 'unresolved' if z=='unresolved' else 'discordant')]+=1
    subsets=[('all',rows),('linear',[r for r in rows if not r['eta']]),('nonlinear',[r for r in rows if r['eta']])]
    for q in (11,24,53,113):subsets.append(('q'+str(q),[r for r in rows if r['q']==q]))
    for n,*_ in B.BASES:
        subsets.append((n,[r for r in rows if r['base']==n]))
        subsets.append((n+'-nonlinear',[r for r in rows if r['base']==n and r['eta']]))
    S={}
    for label,ls in subsets:
        S[label]={}
        for p in PRED:
            obs=[r['predictions'][p]['global_flags'] for r in ls if p in r['predictions']];rr=[z['relative'] for z in obs]
            S[label][p]=dict(relative=R.safe_stats(rr),unresolved_global=sum(x is None for x in rr),failed=len(ls)-len(rr),
                             certified_1pct=sum(z['cert1pct'] for z in obs),certified_10pct=sum(z['cert10pct'] for z in obs))
    return dict(trajectories=len(rows),steps=sum(r['steps_evaluated'] for r in rows),failures=fails,predictor_failures=dict(predfails),
                checks=dict(checks),native_stops=dict(stops),actual_global_arithmetic_norm=R.safe_stats([r['actual'] for r in rows]),
                strata=S,ranks={k:dict(v) for k,v in rank.items()})

def main():
    mode=sys.argv[1] if len(sys.argv)>1 else 'full';Ns=(2,4,6) if mode=='full' else (2,)
    bs=B.BASES if mode=='full' else B.BASES[:1];qs=(11,24,53,113) if mode=='full' else (11,53)
    rows=[];fails=[]
    for N,k in product(Ns,('gauss','lobatto','radau')):
        A=B.tableaux(N,k)
        for q in qs:
            M=B.store_method(A,q)
            for base,eta,nn,p in product(bs,(0,4),(4,16),R.POL):
                try:r=trajectory(A,M,base+(eta,),nn,q,p);rows.append(r)
                except (ArithmeticError,ValueError,OverflowError,ZeroDivisionError) as e:fails.append(dict(method=A['name'],q=q,base=base[0],eta=eta,steps=nn,policy=p,error=str(e)))
        print('PROGRESS',A['name'],len(rows),len(fails),file=sys.stderr,flush=True)
    raw=json.dumps(dict(records=rows,failures=fails),sort_keys=True,separators=(',',':'),allow_nan=False)+'\n'
    z=summary(rows,fails);z['detail_sha256']=hashlib.sha256(raw.encode()).hexdigest()
    print(json.dumps(z,sort_keys=True,separators=(',',':'),allow_nan=False))
if __name__=='__main__':main()
