"""Single unlocated continuous RHS kink. Exact quadrature Peano-kernel scores; independent nonlinear crossings.
An order-p smooth principal defect is NOT the right prediction for an event step.
"""
import math,statistics as st,itertools,sys,json,argparse
from fractions import Fraction as F
from pathlib import Path
from collections import defaultdict
import numpy as np
import gmpy2 as G
from scipy.stats import spearmanr
P=argparse.ArgumentParser();P.add_argument('--tables-dir',type=Path,required=True);P.add_argument('--atlas-dir',type=Path,required=True);P.add_argument('--phases',type=int,default=128);P.add_argument('--output',type=Path);args=P.parse_args()
sys.path[:0]=[str(args.tables_dir.resolve()),str(args.atlas_dir.resolve())];from tables import load,Q,table;from jet import J
def kernel(x,b,c):return sum(z*max(0,k-x) for k,z in zip(c,b))-(1-x)**2/2
def exact(b,c):
    b=list(map(F,b));c=list(map(F,c));pts=sorted({F(0),F(1)}|{x for x in c if 0<x<1});v=F(0);worst=F(0)
    for lo,hi in zip(pts,pts[1:]):
        active=[j for j,x in enumerate(c) if x>lo];C=sum(b[j]*c[j] for j in active)-F(1,2);B=1-sum(b[j] for j in active)
        coeff=[C,B,-F(1,2)]
        v+=sum(a*z*(hi**(i+j+1)-lo**(i+j+1))/(i+j+1) for i,a in enumerate(coeff) for j,z in enumerate(coeff))
        for x in [lo,hi]+([B] if lo<B<hi else []):worst=max(worst,abs(kernel(x,b,c)))
    assert v>0 and worst>0;return v,worst
def coeffs(f,y,N):
    # Fixed-time-origin power series of each smooth branch around its crossing.
    a=[[G.mpfr(v)] for v in y]
    for k in range(N):
        z=f(tuple(J(u) for u in a))
        for i,zz in enumerate(z):
            ci=zz.a[k] if isinstance(zz,J) else (zz if k==0 else 0)
            a[i].append(ci/(k+1))
    return a
def evalc(a,x,n):
    def hor(pol):
        u=G.mpfr(0)
        for rr in pol[:n+1][::-1]:u=x*u+rr
        return u
    return tuple(hor(x0) for x0 in a)
def norm(a):return G.sqrt(sum(x*x for x in a)/len(a))
def sub(a,b):return tuple(x-y for x,y in zip(a,b))
def bench():
    # Smooth extensions in each crossing neighborhood. For Green–Ampt this is
    # the standard min(rain,ponded flux) law and starts never approach F=0.
    n=G.mpfr
    def stom(y,si):
        x,z=y;q=si*5*(2*x-z);return ((1-x)/6-x*q,1-z-z*q)
    def hy(y,si):x,=y;return (n(1) if si<0 else (G.mpq(2,5))*(1+G.mpq(4,5)/x),)
    def ch(y,si):x,v,z=y;gg= -11*x/10 if si<0 else -7*x/10-G.mpq(2,5);return (9*(v-x-gg),x-v+z,-14*v)
    def contact(y,si):x,v=y;return (v,-(1 if si<0 else 5)*x)
    return [('ocean-overturning-reversal',(G.mpq(1,2),1),lambda y:2*y[0]-y[1],stom),('onset-of-soil-ponding',(G.mpq(8,15),),lambda y:y[0]-G.mpq(8,15),hy),('circuit-diode-knee',(1,G.mpq(2,5),G.mpq(-1,5)),lambda y:y[0]-1,ch),('unilateral-spring-engagement',(0,1),lambda y:y[0],contact)]
def prepare(tab):
    A,b=tab;return [[(j,G.mpfr(v)) for j,v in enumerate(r) if v] for r in A],[(j,G.mpfr(v)) for j,v in enumerate(b) if v]
def step(f,y,h,tab):
    d=len(y);A,b=tab;K=[];zero=G.mpfr(0)
    def lift(r):return tuple(z+h*sum((v*K[j][i] for j,v in r),zero) for i,z in enumerate(y))
    for r in A[:max(j for j,a in b)+1]:K.append(f(lift(r)))
    return lift(b)
def main():
 with G.context(precision=224):
    tabs=load()
    # Classic matched fourth-order stability polynomials: different quadratures.
    tabs['Classical RK4']={'p':4,'tab':table([[],[Q(1,2)],[0,Q(1,2)],[0,0,1]],[Q(1,6),Q(1,3),Q(1,3),Q(1,6)]),'family':'classical RK4','group':'design control'}
    tabs['Three-eighths RK4']={'p':4,'tab':table([[],[Q(1,3)],[-Q(1,3),1],[1,-1,1]],[Q(1,8),Q(3,8),Q(3,8),Q(1,8)]),'family':'3/8','group':'design control'}
    inv={};xt={};fp={};tb={};refs=[];X=[G.mpfr(2*i+1)/(2*args.phases) for i in range(args.phases)];R=[]
    for m,z in tabs.items():
        A,b=z['tab'];c=[sum(r) for r in A];v,w=exact(b,c);inv[m]={'order':z['p'],'family':z['family'],'rmsSquaredExact':str(v),'worstExact':str(w),'rms':math.sqrt(v),'worst':float(w),'halfPhase':str(kernel(F(1,2),list(map(F,b)),list(map(F,c))))};tb[m]=prepare(z['tab'])
        xt[m]=np.array([float(kernel(x,list(map(G.mpfr,b)),list(map(G.mpfr,c)))) for x in X])
    for name,state,guard,fn in bench():
        y=tuple(map(G.mpfr,state));left=lambda y:fn(y,-1);right=lambda y:fn(y,1);assert norm(sub(left(y),right(y)))<G.mpfr(2)**-195
        f=lambda y:fn(y,1 if guard(y)>0 else -1)
        l,r=coeffs(left,y,40),coeffs(right,y,40);jvec=tuple(2*(b[2]-a[2]) for a,b in zip(l,r));jump=norm(jvec);assert jump>0
        for div in (16,64,256,1024):
            h=G.mpfr(1)/div;obs={m:[] for m in tabs};res={m:[] for m in tabs};refmax=G.mpfr(0)
            for ind,u in enumerate(X):
                ym=evalc(l,-u*h,40);yp=evalc(r,(1-u)*h,40);assert guard(ym)<0 and guard(yp)>0
                refmax=max(refmax,norm(sub(ym,evalc(l,-u*h,24))),norm(sub(yp,evalc(r,(1-u)*h,24))))
                if name=='unilateral-spring-engagement':
                    rt=G.sqrt(5);forw=(G.sin((1-u)*h*rt)/rt,G.cos((1-u)*h*rt));back=(G.sin(-u*h),G.cos(-u*h));refmax=max(refmax,norm(sub(yp,forw)),norm(sub(ym,back)))
                for m in tabs:
                    z=sub(step(f,ym,h,tb[m]),yp);uz=tuple(x/(h*h*jump) for x in z);k=xt[m][ind]
                    obs[m].append(float(norm(uz)))
                    res[m].append(float(norm(sub(uz,tuple(k*a/jump for a in jvec)))))
            refs.append([name,div,float(refmax)])
            for m in tabs:R.append([name,div,m,math.sqrt(st.mean(x*x for x in obs[m])),max(obs[m]),math.sqrt(st.mean(x*x for x in res[m])),max(res[m])])
    out=dict(phaseMidpoints=args.phases,exact=inv,columns=['RHS','inverseStep','method','normalizedActualRMS','normalizedActualMax','RMSVectorRemainder','maxVectorRemainder'],results=R,refs=refs)
    print('Methods',len(tabs),'crossings',len(bench()),'phases',args.phases,'Nunsplit',len(tabs)*len(bench())*args.phases*4,'maxRef',max(z[-1] for z in refs))
    for m in ('Classical RK4','Three-eighths RK4'):print(m,inv[m])
    for div in (16,64,256,1024):
        zz=[r for r in R if r[1]==div];dev=[abs(math.log2(r[3]/inv[r[2]]['rms'])) for r in zz];print('h=1/'+str(div),'RMS-ratio abs log2 median and q95',*[round(x,6) for x in np.quantile(dev,[.5,.95])])
        for group in ('published','all'):
            concord=[]
            for name,*_ in bench():
                rs={r[2]:r[3] for r in zz if r[0]==name}
                per=[]
                for p0 in (5,6,7,8):
                    ms=[m for m in rs if inv[m]['order']==p0 and (group=='all' or tabs[m]['group']=='published')]
                    a=[]
                    for m,n in itertools.combinations(ms,2):
                        if inv[m]['family']==inv[n]['family']:continue
                        dif=inv[m]['rms']-inv[n]['rms'];ob=rs[m]-rs[n]
                        if abs(ob)>1e-12:a.append((1+np.sign(ob)*np.sign(dif))/2)
                    per.append(st.mean(a) if a else None)
                concord.append(per)
            print(group,'unweighted mean per-problem between-family concordance',np.round(np.array(concord).mean(axis=0),4))
    if args.output:args.output.write_text(json.dumps(out,indent=1,allow_nan=False)+'\n')
if __name__=='__main__':main()
