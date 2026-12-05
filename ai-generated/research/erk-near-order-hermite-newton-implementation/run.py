#!/usr/bin/env python3
"""MPFR direct/sample/Newton algebra comparison on a frozen polynomial panel."""
from newton_map import *
from pathlib import Path
import argparse,json,gzip,hashlib,math,time,statistics
from truth import Poly,trueone
MODES=('raw','sample','algebra')
ORDERS=(7,8,9,12,16)
GRID=(4,8,16,24,32,48)
PREC=(11,24,53,113)
STEPS=(0,1)
STATES=(0,2)

def gzread(p):
    with gzip.open(p,'rt')as f:return json.load(f)
def gzwrite(p,z):
    with gzip.GzipFile(p,'wb',mtime=0)as f:f.write(json.dumps(z,separators=(',',':'),sort_keys=True,allow_nan=False).encode())
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def log2q(v):
    if not v:return None
    with G.context(precision=96):return float(G.log2(G.mpfr(v)))
def norm(v):
    with G.context(precision=256):
        return G.sqrt(sum((G.mpfr(x)**2 for x in v),G.mpfr(0)))
def dif(a,b):return tuple(x-y for x,y in zip(a,b))
def lgerr(a,b,den):
    n=norm(dif(a,b))
    if not n:return None
    with G.context(precision=256):return float(G.log2(n/den))
def evalmap(rep,mode,ix,P,y,dt,bits):
    try:
        with G.context(precision=bits):
            rr=cast(rep,mode,G.mpfr);v=run(rr,mode,ix,P,tuple(map(G.mpfr,y)),G.mpfr(dt))
        return tuple(map(Q,v)),'ok'
    except (Guard,OverflowError,ZeroDivisionError)as e:return None,'guard'
def prep_cases():
    models=json.loads((PANEL/'models.json').read_text())
    cached=HERE/'reference.json.gz'
    if cached.exists():refs=gzread(cached)
    else:
        old=gzread(PANEL/'reused-truth.json.gz');refs=[]
        for mi,m in enumerate(models):
            P=Program(m);assert not P.has_time
            poly=Poly(P)
            if m['id'] in old:
                src=old[m['id']];lookup={(z['step'],z['state']):z for z in src['references']}
            else:src=None;lookup={}
            for si in STEPS:
                for qi in STATES:
                    y=tuple(map(Q,m['frozenStates'][qi]));dt=Q(m['hs'][si])
                    z=lookup.get((si,qi))
                    if z is None:z=trueone(poly,y,dt)
                    refs.append(dict(model=mi,state=qi,step=si,ref=z,
                        reused=src is not None,source=src.get('source')if src else None))
            print('reference',mi,m['id'],'reused',src is not None,flush=True)
        gzwrite(cached,refs)
    ps=[Program(m)for m in models];cases=[]
    for row in refs:
        mi,qi,si=row['model'],row['state'],row['step']
        m=models[mi];P=ps[mi];y=tuple(map(Q,m['frozenStates'][qi]));dt=Q(m['hs'][si]);z=row['ref']
        d=m['physicalDimension'];assert d<=len(y)
        flow=tuple(Q(v)-y[i]for i,v in enumerate(z['endpoint']))[:d]
        den=norm(flow);assert den
        with G.context(precision=256):rl=float(G.log2(G.sqrt(G.mpfr(d))*G.mpfr(Q(z['certifiedRadiusUpper']))/den))
        cases.append(dict(mi=mi,qi=qi,si=si,P=P,y=y,dt=dt,flow=flow,d=d,den=den,ref_log2radius=rl))
    return models,cases

def med(a):
    a=[x for x in a if x is not None]
    return statistics.median(a)if a else None
def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--orders',default=','.join(map(str,ORDERS)))
    ap.add_argument('--grid',default=','.join(map(str,GRID)))
    args=ap.parse_args();orders=tuple(map(int,args.orders.split(',')));grid=tuple(map(int,args.grid.split(',')))
    models,cases=prep_cases();allrows=[];tables=[];checks=[]
    for p in orders:
        for k in grid:
            tab=table(p,k);eta=Q(1,2**k);pole=tab['pole']
            # The high-precision reference for the ill-conditioned raw/sample maps
            # grows with the largest geometric interpolation pole; independent
            # 128-extra-bit checks are applied to every stored map that passes.
            pref=640+4*pole*k
            rs=maxres(tab)if p<=12 else None
            ti=dict(p=p,k=k,pole=pole,log2M=log2q(tab['M']),log2Mhat=log2q(tab['Mhat']),
                    log2Mult=log2q(tab['Mmult']),log2Tinv=log2q(tab['Tinv']),
                    log2delta=log2q(rs)if rs is not None else None)
            tables.append(ti)
            # Exact rational equality on all affine instances at selected k,
            # and two nontrivial quadratic instances, with no high-error floor.
            for cc in [cases[0]]+([next(z for z in cases if z['mi']==1 and z['si']==0)]if p<=9 and k in(4,8)else[]):
                if cc['mi']!=0 or k in(4,16):
                    oo=[run(tab[m],m,tab['ix'],cc['P'],cc['y'],cc['dt'],False)for m in MODES]
                    assert oo[0]==oo[1]==oo[2],('exact map equality',p,k,cc['mi'])
                    checks.append(dict(p=p,k=k,model=cc['mi'],type='rational-equality'))
            # Intended algebra reference for every workload point.
            ideal=[]
            for ci,c in enumerate(cases):
                P,y,dt=c['P'],c['y'],c['dt']
                z,st=evalmap(tab['algebra'],'algebra',tab['ix'],P,y,dt,512);assert st=='ok'
                ideal.append(z)
                if ci%12==0:
                    zz,st=evalmap(tab['algebra'],'algebra',tab['ix'],P,y,dt,640);assert st=='ok'
                    e=lgerr(z,zz,c['den'])
                    assert e is None or e < -350,('algebra reference precision',p,k,ci,e)
                    for m in ('raw','sample'):
                        rr,st=evalmap(tab[m],m,tab['ix'],P,y,dt,pref)
                        assert st=='ok',('intended evaluation',p,k,ci,m)
                        e=lgerr(rr,zz,c['den'])
                        assert e is None or e< -200,('intended map equality',p,k,ci,m,e)
                        checks.append(dict(p=p,k=k,model=c['mi'],state=c['qi'],step=c['si'],type='intended-high-equality',mode=m,log2=e,bits=pref))
            opcs={(mi,m):opcount(tab,m,cases[4*mi]['P'])for mi in range(len(models))for m in MODES}
            for bits in PREC:
                for mode in MODES:
                    stored=roundrep(tab[mode],mode,bits)
                    ib=512 if mode=='algebra'else pref
                    for ci,c in enumerate(cases):
                        P,y,dt=c['P'],c['y'],c['dt'];d=c['d'];den=c['den'];z=ideal[ci][:d]
                        tr=lgerr(z,c['flow'],den)
                        row=dict(p=p,k=k,q=bits,model=c['mi'],state=c['qi'],step=c['si'],mode=mode,
                                 trunc=tr,reference_radius=c['ref_log2radius'],
                                 trunc_resolved=tr is not None and tr>c['ref_log2radius']+4,
                                 ops=opcs[(c['mi'],mode)])
                        s,st=evalmap(stored,mode,tab['ix'],P,y,dt,ib);row['stored_status']=st
                        actual,ast=evalmap(stored,mode,tab['ix'],P,y,dt,bits);row['actual_status']=ast
                        if s is not None:
                            s=s[:d]
                            s2,st2=evalmap(stored,mode,tab['ix'],P,y,dt,ib+128)
                            if s2 is None:
                                row['stored_status']='replay-guard';s=None
                            else:
                                s2=s2[:d];e=lgerr(s,s2,den)
                                # The replay tolerance scales with a large stored map
                                # but leaves >=65 bits beyond binary113 arithmetic.
                                sm=norm(s2)
                                scale=max(0,float(G.log2(sm/den)))if sm else 0
                                if e is not None and e>scale-180:
                                    row['stored_status']='replay-unresolved';s=None
                                else:
                                    row['stored_replay']=e
                                    row['stored_replay_relative_scale']=None if e is None else e-scale
                                    s=s2
                                    row['storage']=lgerr(s,z,den)
                        if actual is not None:
                            actual=actual[:d]
                            row['implemented']=lgerr(actual,z,den)
                            row['total']=lgerr(actual,c['flow'],den)
                            row['total_resolved']=row['total'] is not None and row['total']>c['ref_log2radius']+4
                            if s is not None:row['arithmetic']=lgerr(actual,s,den)
                        allrows.append(row)
            print('table',p,k,'pole',pole,'log2M',round(ti['log2M'],2),
                  'rows',len(allrows),'guards',sum(z['actual_status']!='ok'for z in allrows),
                  flush=True)
            # Seal partial append-only result so a workspace interruption cannot lose completed tables.
            gzwrite(HERE/'cells.json.gz',allrows)
            (HERE/'tables.json').write_text(json.dumps(tables,indent=1,sort_keys=True)+'\n')
            (HERE/'checks.json').write_text(json.dumps(checks,indent=1,sort_keys=True)+'\n')
    print('DONE',len(allrows),'rows',len(checks),'map checks')

if __name__=='__main__':main()
