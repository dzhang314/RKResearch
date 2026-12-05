#!/usr/bin/env python3
"""Paired longer trajectory replay on already-certified prior references.
Physical model/regime/mesh nesting preserved. No new models."""
from pathlib import Path
import sys,os,json,gzip,math,argparse
from concurrent.futures import ProcessPoolExecutor
import gmpy2 as G
B=Path(__file__).resolve().parent
BASE=Path(os.environ.get('RK_TRAJECTORY',str(B.parents[1]/'rk-accuracy-benchmark-lane'))).resolve()
sys.path.insert(0,str(BASE));import trajectory as T;import problems as P
NAMES=('classical','three-eighths','relative-lex','relative-L1','relative-L2','conventional-lex','conventional-L1','conventional-L2')
D=json.loads((B/'tables.json').read_text())['methods']
TAB={n:(tuple(tuple(G.mpq(x)for x in row)for row in D[n]['tableau'][0]),tuple(G.mpq(x)for x in D[n]['tableau'][1]))for n in NAMES}
F=G.mpfr
P0=(11,24,53)
# Exclude earlier deliberately unresolved coarse/stress-regime grids; do not
# count unit transformations or biological transmission calibrations here.
S=[z for z in P.specs if not z.get('stress') and z['key']!='HIRES early transient' and z['model']!='sir']
def invariant(s,y):
    if s['model']=='kepler':
        x,z,u,v=y;return (x*v-z*u,(u*u+v*v)/2-1/G.sqrt(x*x+z*z))
    if s['model']=='top':
        x,z,w=y;m=P.cast(s['m']);return (x*x+z*z,m*x*x+w*w)
    return ()
def run(sp):
    key=sp['key'];rows=[];fails=[]
    with G.context(precision=352):
        ref=[tuple(map(F,x))for x in T.read(BASE/'cache'/f'{T.filename(sp)}.json.gz')]
        x=tuple(map(P.cast,sp['y0']));sc=tuple(map(P.cast,sp.get('scale',[1]*len(x))));hh=P.cast(sp['base_h'])
        norm=lambda a,b:T.discrepancy(a,b,sc)
        inv0=invariant(sp,x)
        for div in (1,2):
            h=hh/div;N=int(max(sp['times'])/h);truth=ref[2//div::2//div]
            assert len(truth)==N
            for name in NAMES:
                tab=TAB[name];high,inc,b0=T.simulate(tab,sp,h,N,352,x);chk,_,bck=T.simulate(tab,sp,h,N,256,x)
                upto=min(len(high),len(chk))
                dd=max((norm(y,z)/(1+norm(y,tuple(0 for _ in y))) for y,z in zip(high[:upto],chk[:upto])),default=F(0))
                # This is a precision convergence check, not a formal error
                # enclosure. Very sensitive dynamics may magnify tiny shifts.
                assert dd<F(2)**-205,(key,name,div,str(dd))
                for duration in sp['times']:
                    k=int(duration/h)
                    if b0 is not None and b0<=k:
                        fails.append([name,div,'high',duration,b0]);continue
                    a=truth[:k];b=high[:k];tr=[float(norm(y,z))for y,z in zip(a,b)];inv=invariant(sp,b[-1])
                    rec=dict(method=name,div=div,horizon=duration,steps=k,truncPeak=max(tr),truncFinal=tr[-1],
                             highReplay=float(dd),invariants=[float(abs(z-w)/abs(w))for z,w in zip(inv,inv0)],rounded={})
                    rows.append(rec)
                for q in P0:
                    rt=T.qtab(tab,q)
                    with G.context(precision=q):xq=tuple(F(v)for v in x)
                    cf,_,bC=T.simulate(rt,sp,h,N,352,x)
                    ini,_,bI=T.simulate(rt,sp,h,N,352,xq)if xq!=x else (cf,None,bC)
                    low,_,bL=T.simulate(rt,sp,h,N,q,xq)
                    for rec in rows:
                        if rec['method']!=name or rec['div']!=div:continue
                        k=rec['steps'];bad=[(lab,n)for lab,n in [('coefficient',bC),('initial',bI),('arithmetic',bL)]if n is not None and n<=k]
                        if bad:fails.append([name,div,q,rec['horizon'],bad]);continue
                        a,b,c,d,e=truth[:k],high[:k],cf[:k],ini[:k],low[:k]
                        # Vector telescoping reference chain; only norms reported.
                        co=[float(norm(y,z))for y,z in zip(c,b)];ar=[float(norm(y,z))for y,z in zip(e,d)];tot=[float(norm(y,z))for y,z in zip(e,a)]
                        rec['rounded'][str(q)]={'coefficientPeak':max(co),'coefficientFinal':co[-1],
                                               'initialFinal':float(norm(d[-1],c[-1])),'arithmeticPeak':max(ar),
                                               'arithmeticFinal':ar[-1],'totalPeak':max(tot),'totalFinal':tot[-1]}
    return key,dict(model=sp['model'],domain=sp['domain'],rows=rows,failures=fails)
def main():
    p=argparse.ArgumentParser();p.add_argument('--workers',type=int,default=3);op=p.parse_args();data={}
    with ProcessPoolExecutor(max_workers=op.workers)as po:
        for key,res in po.map(run,S):
            data[key]=res;print(key,'high cells',len(res['rows']),'failures',len(res['failures']),'max prec gap',max((x['highReplay']for x in res['rows']),default=0),flush=True)
            with gzip.GzipFile(B/'trajectory-results.json.gz','wb',mtime=0) as f:f.write(json.dumps(data,separators=(',',':'),allow_nan=False).encode())
    print(len(data),'prior regimes',len({z['model']for z in data.values()}),'underlying models',sum(len(z['rows'])for z in data.values()),'high cells',sum(len(z['failures'])for z in data.values()),'failure records',flush=True)
if __name__=='__main__':main()
