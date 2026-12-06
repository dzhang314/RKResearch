#!/usr/bin/env python3
"""Exact polynomial catalogue, MPFR Taylor and rational residual/tube certificates."""
from pathlib import Path
import json,gzip,math
from collections import Counter
import gmpy2 as G
from flint import fmpq,fmpq_poly,arb,arb_series,ctx
Q=G.mpq
BASE=Path(__file__).resolve().parent

def read(path):
    p=Path(path);return json.loads(gzip.decompress(p.read_bytes()) if p.suffix=='.gz' else p.read_bytes())
def dump(path,data):
    p=Path(path);raw=(json.dumps(data,separators=(',',':'),ensure_ascii=False,allow_nan=False)+'\n').encode()
    if p.suffix=='.gz':
        with gzip.GzipFile(filename=str(p),mode='wb',mtime=0) as f:f.write(raw)
    else:p.write_bytes(raw)
def cv(a):return arb(fmpq(str(Q(a))))
def rms(x,y=None):
    if y is not None:x=(a-b for a,b in zip(x,y))
    x=tuple(x);return G.sqrt(sum(a*a for a in x)/len(x))

class Program:
    def __init__(self,m):
        self.m=m;self.d=m['dimension']
        self.rows=tuple(tuple((Q(c),tuple(j))for c,j in row)for row in m['monomials'])
        mons={mon for row in self.rows for c,mon in row if c}
        mons|={mon[:i]for mon in list(mons)for i in range(2,len(mon))}
        self.mons=tuple(sorted(mons,key=lambda x:(len(x),x)))
        self.guards=[(g['label'],Q(g['const']),tuple((i,Q(c))for i,c in g['terms']))for g in m['guards']]
    def evaluator(self,cast):
        rows=tuple(tuple((cast(c),mon)for c,mon in row)for row in self.rows);zero=cast(0);one=cast(1)
        def f(t,y):
            x=tuple(y)+(t,);v={}
            for mon in self.mons:
                if not mon:v[mon]=one
                elif len(mon)==1:v[mon]=x[mon[0]]
                elif len(mon)==2:v[mon]=x[mon[0]]*x[mon[1]]
                else:v[mon]=v[mon[:-1]]*x[mon[-1]]
            return tuple(sum((c*v[mon]for c,mon in row),zero)for row in rows)
        return f
    def guard(self,y):
        return all(c+sum(a*Q(y[i])for i,a in row)>0 for _,c,row in self.guards)
    def series(self,t,y,h,N,cast):
        """Taylor coefficients in normalized step variable, exact Q or MPFR."""
        zero=cast(0);one=cast(1);hh=cast(h)
        x=[[cast(v)]for v in y]+[[cast(t),hh]+[zero]*max(0,N-1)]
        rows=tuple(tuple((cast(c),mon)for c,mon in row)for row in self.rows)
        cache={mon:[]for mon in self.mons}
        for k in range(N):
            for mon in self.mons:
                if not mon:a=one if k==0 else zero
                elif len(mon)==1:a=x[mon[0]][k]
                elif len(mon)==2:
                    a1,a2=mon;a=sum((x[a1][j]*x[a2][k-j]for j in range(k+1)),zero)
                else:
                    u=cache[mon[:-1]];v=x[mon[-1]]
                    a=sum((u[j]*v[k-j]for j in range(k+1)),zero)
                cache[mon].append(a)
            for v,row in zip(x,rows):v.append(hh*sum((c*cache[mon][k]for c,mon in row),zero)/(k+1))
        return tuple(tuple(v)for v in x[:-1])
    def certificate(self,t,y,h,a,initialRadius=Q(0)):
        """Exact rational tube and residual proof over the whole normalized step."""
        d=self.d;t=Q(t);h=Q(h);a=[list(map(Q,z))for z in a]
        tube=Q(1,64);x=a+[[t,h]]
        polys=[fmpq_poly([fmpq(str(z))for z in a])for a in x]
        mon={};one=fmpq_poly([1])
        for m in self.mons:
            if not m:mon[m]=one
            elif len(m)==1:mon[m]=polys[m[0]]
            elif len(m)==2:mon[m]=polys[m[0]]*polys[m[1]]
            else:mon[m]=mon[m[:-1]]*polys[m[-1]]
        eps=Q(0);lip=Q(0);mag=[sum(map(abs,z))+tube for z in a]+[abs(t)+abs(h)]
        for i,row in enumerate(self.rows):
            res=polys[i].derivative();bound=Q(0)
            for c,m in row:
                res-=fmpq(str(h*c))*mon[m]
                for j,v in enumerate(m):
                    if v<d:bound+=abs(c)*math.prod(mag[w]for k,w in enumerate(m)if k!=j)
            eps=max(eps,sum(abs(Q(str(z)))for z in res.coeffs()));lip=max(lip,abs(h)*bound)
        start=max(abs(z[0]-Q(v))for z,v in zip(a,y));delta=Q(initialRadius)+start
        growth=int(G.ceil(2*lip));rad=Q(2)**growth*(delta+eps)
        if rad>=tube:raise ArithmeticError(('tube',self.m['id'],float(rad),float(lip)))
        guardLower=None
        for label,c,row in self.guards:
            g=[Q(0)]*len(a[0]);g[0]=c
            for i,w in row:
                for j,z in enumerate(a[i]):g[j]+=w*z
            lower=g[0]-sum(map(abs,g[1:]))-rad*sum(abs(w)for i,w in row)
            if lower<=0:raise ArithmeticError(('reference guard',self.m['id'],label,float(lower)))
            guardLower=lower if guardLower is None else min(guardLower,lower)
        return tuple(sum(z)for z in a),rad,dict(residual=float(eps),lipschitz=float(lip),growthExponent=growth,
                radiusBeforeRound=float(rad),guardLower=None if guardLower is None else float(guardLower))
    def advance(self,t,y,h,rad0=Q(0),N=40,bits=320):
        with G.context(precision=bits):
            a=self.series(t,y,h,N,G.mpfr)
            end,rad,rec=self.certificate(t,y,h,a,rad0)
            rounded=tuple(G.mpfr(z)for z in end)
            rad+=max(abs(Q(v)-z)for v,z in zip(rounded,end))
        with G.context(precision=80,round=G.RoundUp):up=str(Q(G.mpfr(rad)))
        rec.update(radius=float(rad),radiusUpper=up)
        return rounded,rad,rec
    def plain(self,t,y,h,N=32,bits=256):
        with G.context(precision=bits):
            a=self.series(t,y,h,N,G.mpfr)
            return tuple(sum(z,G.mpfr(0))for z in a)


def refs_one(m):
    from scipy.integrate import solve_ivp
    import numpy as np
    from models import physical
    P=Program(m);H=Q(m['h']);out=[];gross=0.;alternate=0.
    for i,x in enumerate(m['states']):
        y=tuple(map(Q,x))
        for div in (1,2,4):
            h=H/div;v,rad,c=P.advance(Q(0),y,h)
            with G.context(precision=280):alt=P.plain(Q(0),y,h/2);alt=P.plain(h/2,alt,h/2);diff=float(rms(tuple(map(G.mpfr,v)),tuple(map(G.mpfr,alt))))
            alternate=max(alternate,diff)
            sol=solve_ivp(lambda t,z:physical(m['id'],t,list(z),lambda a,b:a/b),(0.,float(h)),list(map(float,y)),method='DOP853',rtol=5e-14,atol=1e-16)
            assert sol.success
            dd=float(np.linalg.norm(sol.y[:,-1]-np.array(list(map(float,v))))/math.sqrt(P.d));gross=max(gross,dd)
            assert dd<1e-11*(1+max(map(abs,map(float,v)))) and diff<1e-26
            out.append(dict(state=i,div=div,h=str(h),endpoint=list(map(lambda a:str(Q(a)),v)),certificate=c,alternate=diff,dop853=dd))
    # One finite trajectory per model, with independent certified segment endpoints.
    # The final endpoint is common to H and H/2 RK grids.
    y=tuple(map(Q,m['states'][0]));rad=Q(0);hs=H/2;cs=[]
    for j in range(16):y,rad,c=P.advance(j*hs,y,hs,rad0=rad);cs.append(c)
    sol=solve_ivp(lambda t,z:physical(m['id'],t,list(z),lambda a,b:a/b),(0.,float(8*H)),list(map(float,map(Q,m['states'][0]))),method='DOP853',rtol=5e-14,atol=1e-16)
    assert sol.success
    dd=float(np.linalg.norm(sol.y[:,-1]-np.array(list(map(float,y))))/math.sqrt(P.d));assert dd<1e-11*(1+max(map(abs,map(float,y))))
    gross=max(gross,dd)
    return dict(id=m['id'],local=out,globalReference=dict(horizon=str(8*H),endpoint=list(map(lambda a:str(Q(a)),y)),certificates=cs,dop853=dd),maxDOP853RMS=gross,maxAlternateTaylorRMS=alternate)

if __name__=='__main__':
    import argparse,concurrent.futures
    a=argparse.ArgumentParser();a.add_argument('--workers',type=int,default=2);a.add_argument('--ids',nargs='*');args=a.parse_args()
    M=[m for m in read(BASE/'catalog.json')if not args.ids or m['id']in args.ids];out=[]
    with concurrent.futures.ProcessPoolExecutor(max_workers=args.workers)as pool:
        fs=[pool.submit(refs_one,m)for m in M]
        for f in fs:
            r=f.result();out.append(r);print(r['id'],'local radius',max(x['certificate']['radius']for x in r['local']),'global radius',r['globalReference']['certificates'][-1]['radius'],'alt',r['maxAlternateTaylorRMS'],'dop853',r['maxDOP853RMS'],flush=True)
    dump(BASE/'references.json.gz',out)
