#!/usr/bin/env python3
"""Polynomial Taylor truth, with exact rational residual and Lipschitz tube certificates."""
from pathlib import Path
import json,gzip,math
import gmpy2 as G
from models import Q,load,physical,BASE
import numpy as np
from scipy.integrate import solve_ivp

def read(path):
    with gzip.open(path,'rt')as f:return json.load(f)
def dump(path,v):
    path.parent.mkdir(parents=True,exist_ok=True)
    with gzip.GzipFile(path,'wb',mtime=0)as f:f.write(json.dumps(v,separators=(',',':'),allow_nan=False).encode())

class Polynomial:
    def __init__(self,s):
        self.s=s
        self.mons=sorted({k for row in s.rows for k in row})
        index={k:i for i,k in enumerate(self.mons)}
        self.rows=[[(index[k],c)for k,c in sorted(r.items())]for r in s.rows]
    def field(self,bits):
        with G.context(precision=bits):
            F=G.mpfr;zero=F(0);one=F(1)
            rows=[[(j,F(c))for j,c in r]for r in self.rows]
        mons=self.mons
        def f(t,x):
            z=tuple(x)+(t,)
            m=[one if not k else z[k[0]] if len(k)==1 else z[k[0]]*z[k[1]] for k in mons]
            return tuple(sum((c*m[j]for j,c in r),zero)for r in rows)
        return f

def series(P,t,y,h,N,bits):
    with G.context(precision=bits):
        F=G.mpfr;z=F(0);h=F(h);x=[[F(v)]for v in y]+[[F(t),h]+[z]*(N-1)]
        rows=[[(j,F(c))for j,c in r]for r in P.rows]
        for k in range(N):
            m=[]
            for mon in P.mons:
                if not mon:m.append(F(1)if not k else z)
                elif len(mon)==1:m.append(x[mon[0]][k])
                else:
                    a,b=mon
                    # The clock series has only two nonzero coefficients.
                    if b==P.s.d:
                        m.append(x[a][k]*x[b][0]+(x[a][k-1]*h if k else z))
                    else:
                        m.append(sum((x[a][i]*x[b][k-i]for i in range(k+1)),z))
            inc=[h*sum((c*m[j]for j,c in r),z)/(k+1)for r in rows]
            for a,b in zip(x,inc):a.append(b)
        return x[:-1]

def convolve(a,b):
    # Exact polynomial convolution on dyadic rationals. Trim zeros for the clock.
    la=len(a);lb=len(b)
    while la and not a[la-1]:la-=1
    while lb and not b[lb-1]:lb-=1
    if not la or not lb:return [Q(0)]
    if la>lb:a,b=b,a;la,lb=lb,la
    ans=[Q(0)]*(la+lb-1)
    for i in range(la):
        if not a[i]:continue
        for j in range(lb):
            if b[j]:ans[i+j]+=a[i]*b[j]
    return ans

def certify(P,t,y,h,a,initialRadius):
    """Error in a weighted infinity norm. Everything in this routine is exact rational."""
    s=P.s;d=s.d;t=Q(t);h=Q(h)
    a=[[Q(v)for v in col]for col in a]
    n=len(a[0])-1;x=a+[[t,h]]
    # Displacement is naturally smaller than velocity at grid frequency ~8.
    # These weights are only for the mathematical certificate, not the reported error metric.
    scale=[Q(1)]*d
    if 'thermoelastic' in s.id:scale[:s.params['N']]=[Q(1,8)]*s.params['N']
    tube=Q(1,64)
    start=max(abs(r[0]-Q(v))/w for r,v,w in zip(a,y,scale))
    delta=Q(initialRadius)+start
    polys=[]
    for k in P.mons:
        polys.append([Q(1)] if not k else x[k[0]] if len(k)==1 else convolve(x[k[0]],x[k[1]]))
    mag=[sum(map(abs,v))+tube*w for v,w in zip(a,scale)]+[abs(t)+abs(h)]
    eps=Q(0);lip=Q(0)
    for i,row in enumerate(s.rows):
        # Uniform bound for the residual in normalized step variable theta in [0,1].
        r=[Q(0)]*(2*n+1)
        for j in range(n):r[j]=(j+1)*a[i][j+1]
        for j,c in P.rows[i]:
            hh=h*c
            for k,v in enumerate(polys[j]):r[k]-=hh*v
        eps=max(eps,sum(map(abs,r))/scale[i])
        # Exact upper bound on induced weighted infinity Jacobian on the whole tube.
        L=Q(0)
        for mon,c in row.items():
            if len(mon)==1 and mon[0]<d:L+=abs(c)*scale[mon[0]]
            elif len(mon)==2:
                j,k=mon
                if j<d:L+=abs(c)*scale[j]*mag[k]
                if k<d:L+=abs(c)*scale[k]*mag[j]
        lip=max(lip,abs(h)*L/scale[i])
    # exp(lip) <= 2^ceil(2 lip): ln(2)>1/2. Tube bootstrap.
    B=Q(2)**int(G.ceil(2*lip));rad=B*(delta+eps)
    if rad>=tube:raise ArithmeticError(('certificate tube too small',s.id,float(rad),float(eps),float(lip)))
    exact_end=[sum(v)for v in a]
    ix=range(d)
    if 'thermoelastic' in s.id:ix=range(2*s.params['N'],d)
    lower=None
    if any(k in s.id for k in ('fractional','thermoelastic','broadwell','fokker-planck')):
        lower=min(a[i][0]-sum(map(abs,a[i][1:]))-rad*scale[i]for i in ix)
        assert lower>0,(s.id,'positive-branch proof',float(lower))
    rec=dict(residualBound=float(eps),weightedLipschitz=float(lip),
             growthExponent=int(G.ceil(2*lip)),initialRadius=float(delta),
             endpointBeforeRounding=float(rad),positiveBranchLowerBound=float(lower)if lower is not None else None)
    return exact_end,rad,scale,rec

def advance(P,t,y,h,degree=40,bits=256,delta=Q(0)):
    a=series(P,t,y,h,degree,bits)
    end,rad,scale,rec=certify(P,t,y,h,a,delta)
    with G.context(precision=bits):
        z=tuple(G.mpfr(v)for v in end)
    r=max(abs(Q(v)-w)/g for v,w,g in zip(z,end,scale))
    rad+=r
    # Retain an exact dyadic upper bound as well as the nearest float display.
    with G.context(precision=80,round=G.RoundUp):
        up=str(Q(G.mpfr(rad*max(scale))))
    rec.update(endpointRounding=float(r),certifiedWeightedRadius=float(rad),
               certifiedOrdinaryRadius=float(rad*max(scale)),certifiedOrdinaryRadiusUpper=up)
    return z,rad,rec

def plain_advance(P,t,y,h,N,bits):
    a=series(P,t,y,h,N,bits)
    with G.context(precision=bits):
        return tuple(sum(v,G.mpfr(0))for v in a)
def rms(x,y):
    return G.sqrt(sum((G.mpfr(v)-G.mpfr(w))**2 for v,w in zip(x,y))/len(x))
def independent_solution(s,ts):
    x=np.array(list(map(float,s.x0)))
    sol=solve_ivp(lambda t,y:np.array(physical(s,t,list(map(float,y))),float),
                  (0.,float(ts[-1])),x,t_eval=np.array(list(map(float,ts))),
                  method='DOP853',rtol=5e-14,atol=2e-16)
    assert sol.success and len(sol.t)==len(ts),(s.id,sol.message)
    return sol.y.T

def truth_one(s):
    P=Polynomial(s);h=s.h/2;cnt=16;ts=[h*j for j in range(cnt+1)]
    # Begin from exact rational IC. All future centres are exact dyadic numbers.
    x=tuple(s.x0);Y=[list(map(str,x))];records=[];delta=Q(0);bounds=[0.]
    for t in ts[:-1]:
        x,delta,rec=advance(P,t,x,h,delta=delta);Y.append([str(Q(v))for v in x])
        records.append(rec);bounds.append(rec['certifiedOrdinaryRadius'])
    # An independent physical RHS solver and a distinct Taylor degree/mesh.
    U=independent_solution(s,ts)
    ref=np.array([[float(Q(v))for v in row]for row in Y])
    dd=float(np.max(np.sqrt(np.mean((ref-U)**2,axis=1))))
    assert dd<1e-9*(1+float(np.max(abs(ref)))),(s.id,dd)
    with G.context(precision=256):
        u=tuple(s.x0);de=0.
        for k in range(8):
            u=plain_advance(P,2*k*h,u,2*h,36,224)
            de=max(de,float(rms(u,[Q(v)for v in Y[2*k+2]])))
    assert de<1e-28*(1+float(np.max(abs(ref)))),(s.id,de)
    # Each local reference starts from the exactly stated vector, including stored
    # midpoint centre. It does not silently include uncertainty in its starting point.
    local={}
    for reg,k in [(0,0),(1,8)]:
        t=ts[k];y=tuple(map(Q,Y[k]))
        for div in (1,2):
            dsub=s.h/(div*2);z=y;rad=Q(0);rr=[]
            for j in range(2):z,rad,rec=advance(P,t+j*dsub,z,dsub,delta=rad);rr.append(rec)
            local[f'{reg}/{div}']=dict(time=str(t),initial=list(map(str,y)),
                  endpoint=[str(Q(v))for v in z],certifiedRadius=rr[-1]['certifiedOrdinaryRadius'],
                  steps=rr)
    out=dict(id=s.id,dimension=s.d,times=list(map(str,ts)),states=Y,radii=bounds,certificates=records,
             maxDOP853RMS=dd,maxAlternateTaylorRMS=de,local=local)
    return out

if __name__=='__main__':
    import argparse
    from concurrent.futures import ProcessPoolExecutor
    p=argparse.ArgumentParser();p.add_argument('--workers',type=int,default=2)
    p.add_argument('--ids',nargs='*');args=p.parse_args()
    cases=[s for s in load()if not args.ids or s.id in args.ids]
    with ProcessPoolExecutor(max_workers=args.workers)as po:
        fs=[po.submit(truth_one,s)for s in cases]
        for s,fx in zip(cases,fs):
            r=fx.result();dump(BASE/'cache'/f'{s.id}-truth.json.gz',r)
            print(s.id,'truth radius',max(r['radii']),'local radius',max(a['certifiedRadius']for a in r['local'].values()),
                  'alternative Taylor',r['maxAlternateTaylorRMS'],'independent DOP853',r['maxDOP853RMS'],flush=True)
