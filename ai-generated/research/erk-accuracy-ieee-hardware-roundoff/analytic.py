#!/usr/bin/env python3
"""Exact-flow control for an existing noncommuting linear time-dependent ODE.

The analytic solution at arbitrary t0,y0 is
  y1=(x0-t0*y0)*exp(-tau)+(t0+tau)*y0*exp(2*tau),
  y2=y0*exp(2*tau).
The trajectory clock-grid rounding is isolated from tableau and arithmetic.
"""
from common import *
from replay import refs,bitsline,stats,diff,norm
import numpy as np,gzip,itertools
from collections import defaultdict
MODEL='noncommuting-linear-time'
DESIGN={'model':MODEL,'scope':'Reuse frozen analytic application, all local states/methods/formats/steps/policies and all existing trajectory states for this model.',
 'exactSolution':'Y(t0+tau)=((x0-t0*y0) exp(-tau)+(t0+tau)y0 exp(2tau), y0 exp(2tau))',
 'localChannels':['truncation','tableauStorage','arithmetic','total'],
 'globalChannels':['truncationExactGrid','externalClockGrid','tableauStorage','arithmetic','total'],
 'normalization':'u times Euclidean norm of exact-flow increment or final state; signed vectors summed before computing RMS. 320-bit reference, dual precision exact-flow calculation.',
 'grid':'Global fixed target 1/4. Ideal reference with exact grid t0+n*h, second reference with t_n rounded once as in native solver.'}
def trueflow(t,y,T,q=320):
    with G.context(precision=q):
        t=G.mpfr(t);x,z=map(G.mpfr,y);T=G.mpfr(T);w=z*G.exp(2*T)
        return ( (x-t*z)*G.exp(-T)+(t+T)*w,w )
def flatten(v):return [x for r in v for x in r]
def get_native(rows,fmt):
    d=len(rows[0])//2
    return [(tuple(G.mpfr(bits_q(x,fmt))for x in row[:d]),tuple(G.mpfr(bits_q(x,fmt))for x in row[d:]))for row in rows]
def compute(fmt,glob):
    P=PROGS[MOD[MODEL]['index']]
    label=('global'if glob else 'local')+str(fmt)
    cells=defaultdict(list);maxref=0.
    with G.context(precision=384),gzip.open(BASE/(label+'.native.gz'),'rb')as f:
        for idx,(m,v,a,st,N,h)in enumerate(cases(fmt,glob)):
            raw=[]
            for pol in range(4):
                ii,p,flags,row=bitsline(f);assert (ii,p,flags)==(idx,pol,0)
                raw.append(row)
            if m['id']!=MODEL:continue
            t,y=inputs(st,fmt);T=N*h
            X=trueflow(t,y,T);Y=trueflow(t,y,T,192)
            maxref=max(maxref,float(norm(diff(X,Y))/norm(X)))
            T0=table(v);T1=table(v,fmt);name=next(k for k,x in METHODS.items()if x['index']==v['index'])
            u=G.exp2(-FORMATS[fmt][0])
            native=get_native(raw,fmt)
            if glob:
                exactgrid=[t+i*h for i in range(N)]
                grid=[format_bits_q(x,fmt)for x in exactgrid]
                A=refs(T0,P,t,y,h,320,grid=exactgrid)[1]
                B=refs(T0,P,t,y,h,320,grid=grid)[1]
                C=refs(T1,P,t,y,h,320,grid=grid)[1]
                den=u*norm(X);cv=lambda x:np.array([float(v/den)for v in x])
                z=[cv(diff(A,X)),cv(diff(B,A)),cv(diff(C,B))]
                r=[]
                for k,nat in enumerate(native):
                    rr=cv(diff(nat[1],C));total=cv(diff(nat[1],X))
                    # Signed decomposition, exact MPFR high precision aside from output
                    # storage here as binary64 diagnostics.
                    assert np.linalg.norm(total-sum(z+[rr]))<=1e-12*max(np.linalg.norm(total),*(np.linalg.norm(v)for v in z+[rr]),1)
                    r.append([float(np.linalg.norm(v0))for v0 in z+[rr,total]])
                cells[name,N].append(r)
            else:
                exact=(diff(X,tuple(map(G.mpfr,y))),X)
                A=refs(T0,P,t,y,h,320);B=refs(T1,P,t,y,h,320)
                den=[u*norm(v0)for v0 in exact]
                rr=[]
                for k,nat in enumerate(native):
                    channels=[]
                    for j in range(2):
                        cv=lambda x:np.array([float(v0/den[j])for v0 in x])
                        z=[cv(diff(A[j],exact[j])),cv(diff(B[j],A[j])),cv(diff(nat[j],B[j])),cv(diff(nat[j],exact[j]))]
                        assert np.linalg.norm(z[-1]-sum(z[:-1]))<=1e-12*max(np.linalg.norm(v0)for v0 in z+[np.ones(1)])
                        channels.append(z)
                    rr.append(channels)
                cells[name,a].append(rr)
        assert not f.read(1)
    assert maxref<2.**-140
    out=[]
    for (n,k),v in cells.items():
        if glob:
            a=np.asarray(v,float)
            out.append({'method':n,'steps':k,'stateRuns':len(v),'RMS':np.sqrt(np.mean(a*a,axis=0)).tolist()})
        else:
            a=np.asarray(v,float);w=np.linalg.norm(a,axis=-1)
            out.append({'method':n,'step':k,'stateRuns':len(v),'RMS':np.sqrt(np.mean(w*w,axis=0)).tolist()})
    print(label,len(out),'analytic cells',maxref,flush=True)
    return {'format':fmt,'global':glob,'maxRelativeExactFlowReplayDifference':maxref,'cells':out}
def main():
    p=BASE/'analytic-design.json'
    if not p.exists():dump(p,DESIGN)
    else:assert json.loads(p.read_text())==DESIGN
    rs={}
    for fmt,glob in itertools.product(FORMATS,(False,True)):
        rs[('global'if glob else 'local')+str(fmt)]=compute(fmt,glob)
    with gzip.GzipFile(BASE/'analytic-cells.json.gz','wb',mtime=0)as f:f.write(json.dumps(rs,separators=(',',':'),sort_keys=True,allow_nan=False).encode())
    print('done')
if __name__=='__main__':main()
