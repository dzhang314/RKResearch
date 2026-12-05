"""Exact Peano-kernel peak and independent time/level-localized physical IVPs."""
from pathlib import Path
import sys,os,math,json,statistics
from collections import defaultdict
import gmpy2 as G
import numpy as np
from scipy.stats import rankdata
B=Path(__file__).parent.resolve()
for p in (B.parent,B.parent/'erk-accuracy-measures-high-order-trajectory'):
    if (p/'tables.py').exists():sys.path.insert(0,str(p));break
from tables import load,Q
F=G.mpfr
def kernel(tab,a):
    A,b=tab;c=list(map(sum,A));return sum(w*max(0,x-a) for w,x in zip(b,c))-(1-a)**2/2
def peak(tab):
    A,b=tab;c=list(map(sum,A));bounds=sorted(set([Q(0),Q(1)]+[x for x in c if 0<x<1]));points=set(bounds)
    for u,v in zip(bounds,bounds[1:]):
        z=(u+v)/2;t=1-sum(w for w,x in zip(b,c) if x>z)
        if u<t<v:points.add(t)
    best=max(abs(kernel(tab,a)) for a in points)
    return best,[a for a in sorted(points) if abs(kernel(tab,a))==best],bounds
def advance(f,tab,t,y,h):
    A,b=tab;s=len(b);K=[]
    for row in A:
        c=sum(row);z=tuple(u+h*sum(w*k[j] for w,k in zip(row,K) if w) for j,u in enumerate(y))
        K.append(f(t+c*h,z))
    return tuple(u+h*sum(w*k[j] for w,k in zip(b,K) if w) for j,u in enumerate(y))
def mptab(tab):return tuple(tuple(F(z) for z in row) for row in tab[0]),tuple(F(z) for z in tab[1])
def models():
    def pred(kind,y,step,phase):
        h=F(step);a=F(phase);T=h*a;d=h-T
        if kind=='ramp':return (F(0),),(d*d/2,),lambda t,y:(max(t-T,F(0)),),lambda t,y:(F(0),),lambda t,y:(t-T,),0
        if kind=='valve':
            y=(T,);v=((G.exp(-d)-1),)
            return y,v,lambda t,y:(-1+max(-y[0],F(0)),),lambda t,y:(F(-1),),lambda t,y:(-1-y[0],),0
        if kind=='contact':
            y=(T-T*T/2,-1+T);v=(G.cos(d)-1-G.sin(d),-G.sin(d)-G.cos(d))
            return y,v,lambda t,y:(y[1],-1+max(-y[0],F(0))),lambda t,y:(y[1],F(-1)),lambda t,y:(y[1],-1-y[0]),1
    return pred
def test():
    ms=load();pred=models();scores={};res={}
    for name,m in ms.items():
        tab=m['tab'];k,ext,_=peak(tab);assert k>0
        ps=[Q(j,32) for j in range(1,32)]+[x for x in ext if 0<x<1]
        # Boundary extrema must be included too; these are switching exactly at step start/end.
        ps=sorted(set(ps+ext));out={};arr=mptab(tab)
        vals=[]
        for kind in ('ramp','contact','valve'):
            curves=[]
            for h in (Q(1,8),Q(1,32),Q(1,128),Q(1,512)):
                er=[];clean=[];phase_err=[]
                for a in ps:
                    hh=F(h);time=hh*F(a);y,v,ff,off,on,j=pred(kind,None,h,a)
                    z=advance(ff,arr,0,y,hh);low=advance(off,arr,0,y,time);aligned=advance(on,arr,time,low,hh-time)
                    rhs=hh*hh
                    er.append(abs((z[j]-v[j])/rhs))
                    clean.append(max(abs(a-b) for a,b in zip(aligned,v)))
                    phase_err.append(abs((z[j]-v[j])/rhs-F(kernel(tab,a))))
                if kind=='ramp':assert max(phase_err)<F('1e-49') and max(clean)<F('1e-50'),(kind,name,h)
                curves.append(dict(h=str(h),worst_normalized=float(max(er)),relative_peak_error=float(abs(max(er)-F(k))/F(k)),worst_normalized_kernel_difference=float(max(phase_err)),worst_split_state_error=float(max(clean))))
            out[kind]=curves
        res[name]=out;scores[name]={'peak':str(k),'peak_float':float(k),'extrema':[str(a) for a in ext],'within_step_nodes':all(0<=sum(row)<=1 for row in tab[0]),'p':m['p'],'s':len(tab[1])}
    summary={}
    for kind in ('contact','valve'):
        for j in range(4):
            z={m:v[kind][j] for m,v in res.items()};a=[scores[m]['peak_float'] for m in z];b=[v['worst_normalized'] for v in z.values()]
            rho=float(np.corrcoef(rankdata(a),rankdata(b))[0,1]);rr=sorted(v['relative_peak_error'] for v in z.values());summary[kind+'@'+z[next(iter(z))]['h']]=dict(rho=rho,med_relative_peak_error=statistics.median(rr),max_relative_peak_error=max(rr))
    (B/'kink-results.json').write_text(json.dumps(dict(scores=scores,cases=res,summary=summary),separators=(',',':'))+'\n')
    for m,r in summary.items():print(m,r)
    print('K range',sorted((v['peak_float'],k) for k,v in scores.items())[0],sorted((v['peak_float'],k) for k,v in scores.items())[-1])
if __name__=='__main__':
    with G.context(precision=208):test()
