"""Uniform temporal error, exactly manufactured Dirichlet diffusion; this is an affine-linear ODE."""
from pathlib import Path
from types import FunctionType
import sys,math,json,itertools,functools
import numpy as np
from scipy.fft import idst
from scipy.integrate import quad
import gmpy2 as G
import sympy as S
from sympy import QQ
from sympy.polys.fields import field
B=Path(__file__).resolve().parent
for p in (B.parent/'erk-accuracy-measures-application-atlas',B.parent/'erk-accuracy-measures-high-order-trajectory',B.parent/'structure_atlas',B.parent,B.parent.parent/'structure_atlas',B.parent.parent):
    if (p/'matched.py').exists() or (p/'published-tableaux.json').exists():sys.path.insert(0,str(p))
from tables import Q,analyze,table,load
from matched import tableau,U
def funcs(A,b):
    mv=lambda x:[sum(a*t for a,t in zip(row,x)) for row in A]
    c=mv([1]*len(b))
    # Do not use binary floats in "0/2" during formal calculations.
    t=[w-(v*v*Q(1,2)) for w,v in zip(mv(c),c)]
    H=[Q(0)];R=[Q(1)];x=[Q(1)]*len(b)
    for i in range(len(b)):
        H.append(sum(n*y for n,y in zip(b,t)));R.append(sum(n*y for n,y in zip(b,x)))
        t=mv(t);x=mv(x)
    return R,H
def symbolic():
    K,u,v=field('u,v',QQ);alpha=v*(2-5*u)/240
    tr=FunctionType(tableau.__code__,dict(Q=lambda n,d=1:K(n)/K(d),table=lambda A,b:(tuple(tuple(r[:i]) for i,r in enumerate(A)),tuple(b))))
    R,H=funcs(*tr(u,alpha));assert H==[0,0,0,0,(240*alpha-u)/360,-u*alpha/3,0]
    return [str(x) for x in H]
def cases():
    out={}
    for a in ('1/720','1/1000'):
        for u in (*U,*(('6/25',) if a=='1/1000' else ())):out['matched:'+a+':'+u]=dict(tab=tableau(Q(u),Q(a)),p=5,family='matched rational ERK5',group='matched')
    # Eq (15) of Biswas et al. Primary source in README. Controls are not counted as p5 designs.
    b3=table([[],['1/2'],[1],['-1/2',2,'-1/2']],['1/6','2/3','-1/6','1/3'])
    cl=table([[],['1/2'],[-1,2]],['1/6','2/3','1/6'])
    for n,t in [('classical-Kutta3',cl),('published-ERK312',b3)]:out[n]=dict(tab=t,p=3,family=n,group='WSO controls')
    for n,m in load().items():
        if m['group']=='published':out[n]=m
    return out
def hor(coeff,z):
    res=0
    for c in coeff[::-1]:res=res*z+c
    return res
def stable_unit_interval(rr):
    # Rational Bernstein coefficients of R(-x) and (1-R(-x))/x certify 0<R(z)<1 on [-1,0).
    p=[(-1)**j*c for j,c in enumerate(rr)];pq=(p,[-c for c in p[1:]])
    ans=[]
    for coeff in pq:
        n=len(coeff)-1
        ans.append(min(sum(coeff[i]*Q(math.comb(k,i),math.comb(n,i)) for i in range(k+1)) for k in range(n+1)))
    assert min(ans)>0
    return [str(x) for x in ans]
def kernel(z,RR,HH):
    # H(z)/(1-R(z)) evaluated after cancelling a common z, without subtracting close numbers.
    return -hor(HH[1:],z)/hor(RR[1:],z)
def spec(n,refine,rr,hh,k=Q(1,4),T=Q(1,16)):
    # n intervals, n-1 interior nodes; h and T are physical. Independent sine basis transform.
    h=k/(n*n*refine);m=T/h;assert m.denominator==1;m=int(m)
    j=np.arange(1,n);ang=np.pi*j/(2*n);zz=-4*float(k/refine)*np.sin(ang)**2
    r=[float(t) for t in rr];g=[float(t) for t in hh]
    om=zz*hor(r[1:],zz);assert np.max(om)<0 and np.min(om)>-1
    gain=kernel(zz,r,g)*(-np.expm1(m*np.log1p(om)))
    v=np.where(j%2==1,np.sqrt(2/n)/np.tan(ang),0.)
    # We store errors divided by h^2 until end; exact solution g(T) never subtracted.
    errhat=v*gain;space=idst(errhat,type=1,norm='ortho')
    rms=np.linalg.norm(errhat)/np.sqrt(n-1)
    assert abs(rms-np.sqrt(np.mean(space**2)))<1e-13*(1+rms)
    return [float(h),m,*[float(h*h)*v for v in (rms,np.max(np.abs(space)),np.mean(np.abs(space)))],float(space[0])]
def limit(rr,hh,k=Q(1,4)):
    r=[float(x) for x in rr];g=[float(x) for x in hh]
    def fun(x):
        t=math.pi*x/2;return kernel(-4*float(k)*math.sin(t)**2,r,g)/math.tan(t)
    J,er=quad(lambda x:fun(x)**2,0,1,epsabs=1e-38,epsrel=5e-14)
    first,err=quad(lambda x:fun(x)*math.sin(math.pi*x),0,1,epsabs=1e-26,epsrel=5e-14)
    return dict(scaled_rms=math.sqrt(max(0,J)),quad_err=er,scaled_first_node=first)
def direct(n,refine,tab,prec=170,k=Q(1,4),T=Q(1,16)):
    # Actual time integration with no modal forcing trick. g=t^2/2, interior forcing g'=t, boundary g(t).
    with G.context(precision=prec):
        A,b=tab;h=G.mpfr(k/(n*n*refine));m=int(T*refine*n*n/k);y=[G.mpfr(0)]*(n-1);C=list(map(sum,A))
        def rhs(t,v):
            a=[t*t/2]+v+[t*t/2];return [n*n*(a[i]-2*a[i+1]+a[i+2])+t for i in range(n-1)]
        for j in range(m):
            t=h*j;K=[]
            def st(row):return [e+h*sum(x*wh[i] for x,wh in zip(row,K) if x) for i,e in enumerate(y)]
            for c,row in zip(C,A):K.append(rhs(t+h*c,st(row)))
            y=st(b)
        truth=G.mpfr(T)**2/2;e=[v-truth for v in y];return [float(G.sqrt(sum(x*x for x in e)/(n-1))),float(max(map(abs,e))),float(sum(map(abs,e))/(n-1))]
def sl(xs,ys):
    return math.log(xs/ys,2) if xs>0 and ys>0 else None
def main():
    sym=symbolic();ms=cases();all={};mat=int(0);peak=0;wfloor=0
    for n,m in ms.items():
        p=m['p'];A,b=m['tab'];assert analyze(m)['order']==p
        rr,hh=funcs(A,b);low=next((i for i,x in enumerate(hh) if x),None)
        grid=[spec(j,1,rr,hh) for j in (8,16,32,64,128,256,512,1024,2048,4096,8192)]
        fixed=[spec(8,2**j,rr,hh) for j in range(11)]
        I=limit(rr,hh);slopes=dict(grid=[sl(grid[-2][q],grid[-1][q])/2 if low else None for q in (2,3,4)],fixed=[sl(fixed[-2][q],fixed[-1][q]) for q in (2,3,4)])
        ref=grid[-1][2]*math.sqrt(8192)/grid[-1][0]**2
        if low:
            assert abs(ref/I['scaled_rms']-1)<.0002,(n,ref,I)
            assert abs(slopes['grid'][0]-2.25)<.0002 and abs(slopes['grid'][1]-2)<.0002
        # Independent direct 170-bit *actual* full-step solves: every tableau on 8 intervals;
        # sample larger grid for both controls and three key matched shapes.
        chk={}
        for nn,dd in [(8,1)]+([(16,1),(8,4)] if n in ('classical-Kutta3','published-ERK312','matched:1/720:1/5','matched:1/1000:1/5','matched:1/1000:6/25') else []):
            obs=direct(nn,dd,(A,b));a=spec(nn,dd,rr,hh)[2:5]
            if a[0]:
                rel=max(abs(x/y-1) for x,y in zip(obs,a));assert rel<1e-12,(n,rel,a,obs);peak=max(peak,rel)
            else:rel=None;wfloor=max(wfloor,max(obs));assert max(obs)<1e-49
            chk[str(nn)+'/'+str(dd)]=dict(rms=obs[0],relative_discrepancy=rel);mat+=1
        all[n]=dict(stability_interval_rational_certificate=stable_unit_interval(rr),R=[str(t) for t in rr],H=[str(t) for t in hh],leading_H=low,slopes=slopes,
             joint_refinement=grid,fixed_8_intervals=fixed,continuum=I,direct=chk)
    assert all['classical-Kutta3']['R']==all['published-ERK312']['R'][:4] and all['published-ERK312']['leading_H'] is None
    obj=dict(symbolic_H=sym,scheme_count=len(ms),actual_MPFR_solves=mat,largest_nonzero_relative_discrepancy=peak,zero_control_peak_absolute=wfloor,
             schema=['h','nsteps','RMS','max','mean absolute','signed first node divided by h^2'],methods=all)
    import gzip
    with gzip.GzipFile(filename='',fileobj=open(B/'dirichlet.json.gz','wb'),mode='wb',mtime=0) as f:f.write(json.dumps(obj,allow_nan=False,sort_keys=True,separators=(',',':')).encode())
    print('direct',mat,peak,wfloor,'cases',len(ms));print('fixed H spectrum',[(k,d['leading_H']) for k,d in all.items() if k in ('matched:1/1000:1/5','matched:1/1000:6/25','published-ERK312')])
    for k in ('matched:1/1000:1/5','matched:1/1000:6/25','classical-Kutta3','published-ERK312'):print(k,all[k]['slopes'],all[k]['continuum'])
if __name__=='__main__':main()
