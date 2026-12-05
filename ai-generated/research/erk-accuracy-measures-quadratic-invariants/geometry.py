"""Finite and principal quadratic-invariant error; see accompanying README for scope."""
from pathlib import Path
import argparse,sys,os,math,statistics,hashlib,itertools,json,gzip
from collections import defaultdict
from functools import cache
from concurrent.futures import ProcessPoolExecutor
import numpy as np
from scipy.stats import rankdata
import gmpy2 as G
B=Path(__file__).resolve().parent
P=argparse.ArgumentParser();P.add_argument('--atlas',type=Path);P.add_argument('--tables',type=Path);P.add_argument('--out',type=Path,default=B);P.add_argument('--jobs',type=int,default=3);op=P.parse_args()
for raw,paths in [(op.tables,[B.parent,B.parent/'erk-accuracy-measures-high-order-trajectory']), (op.atlas,[B.parent/'structure_atlas',B.parent/'erk-accuracy-measures-application-atlas'])]:
    path=raw or next(p for p in paths if (p/'tables.py').exists() or (p/'local.py').exists());sys.path.insert(0,str(path))
from local import S,compile_model,norm,dif,ref,check,qt,fieldstep,num
from tables import load,table,Q,fac,sym,trees,size,analyze
from matched import tableau,U
F=G.mpfr
def methods():
    m=load()
    for a,n in [(Q(1,2),'explicit midpoint'),(Q(2,3),'Ralston 2'),(Q(1),'Heun 2')]:
        m[n]={'p':2,'family':'two-stage p2','group':'p2 test','tab':table([[],[a]],[1-1/(2*a),1/(2*a)])}
    for alpha in ('1/720','1/1000'):
        for u in U:m[f'match {alpha} u={u}']={'p':5,'family':'matched R: '+alpha,'group':'matched R','tab':tableau(Q(u),Q(alpha))}
    return m
def pair_score(m):
    p=m['p'];A,b=m['tab'];s=len(b);nz=[[(j,a) for j,a in enumerate(r) if a] for r in A]
    @cache
    def ph(t):return tuple(math.prod(w) for w in zip(*(ax(a) for a in t))) if t else (Q(1),)*s
    @cache
    def ax(t):z=ph(t);return tuple(sum(a*z[j] for j,a in row) for row in nz)
    @cache
    def wt(t):return sum(x*y for x,y in zip(b,ph(t)))
    @cache
    def prod(u,v):return tuple(sorted((*u,v),key=lambda z:(size(z),z)))
    levels={}
    for k in range(2,p+3):
        d=[]
        for j in range(1,k):
            for u in trees(j):
                for v in trees(k-j):
                    ep=wt(u)*wt(v)-wt(prod(u,v))-wt(prod(v,u))
                    d.append(ep/Q(2*sym(u)*sym(v)))
        if k<=p:assert all(z==0 for z in d)
        else:levels[k]=[str(sum(x*x for x in d)),str(max(map(abs,d))),sum(1 for x in d if x),len(d)]
    a=analyze(m);return dict(p=p,group=m['group'],family=m['family'],all_tree_L2=a['treeL2'],relative_max=a['relativeTreeLinf'],chain=a['chainError'],pair_Frobenius=math.sqrt(float(Q(levels[p+1][0]))),pair_sup=float(Q(levels[p+1][1])),levels=levels)
# All invariants here are globally first integrals, not just constraints on one level.
def observ(n,y):
    if n=='harmonic-rotation':x,v=y;return (x*x+v*v,)
    if n=='top':x,v,w=y;return (x*x+v*v,3*x*x/4+w*w)
    if n=='kepler':x,z,u,v=y;return (x*v-z*u,)
    if n=='spherical-pendulum-extrinsic':x,z,q,u,v,w=y;return (x*v-z*u,)
    if n=='toda-open-four':return (2*sum(x*x for x in y[:3])+sum(x*x for x in y[3:]),)
    if n=='point-vortex-plane':x,z,u,v,a,b=y;return (x*x+z*z+2*(u*u+v*v)-a*a-b*b,)
    if n=='landau-lifshitz-single-spin' or n=='cubic-nls-periodic' or n=='rayleigh-gradient-sphere':return (sum(x*x for x in y),)
    if n=='brockett-double-bracket':a,b,c,d,e,f=y;return (a*a+d*d+f*f+2*(b*b+c*c+e*e),)
    if n=='resonant-three-wave-envelope':a,b,c,d,e,f=y;l=a*a+b*b;return (l-c*c-d*d,l+e*e+f*f)
    raise KeyError(n)
def extra(id,vs,x0,eq,h):return dict(id=id,variables=vs.split(),x0=x0,equations=eq.split(';'),aux=[],h=h)
keep={'spherical-pendulum-extrinsic','toda-open-four','point-vortex-plane','landau-lifshitz-single-spin','brockett-double-bracket','resonant-three-wave-envelope','cubic-nls-periodic','rayleigh-gradient-sphere'}
specs=[s for s in S if s['id'] in keep]
specs.extend([extra('harmonic-rotation','x v',['3/4','1/2'],'-v;x','1/8'),extra('top','x v w',['3/4','1/2','-1/4'],'v*w;-x*w;-3*x*v/4','1/8'),extra('kepler','x z u v',['1','1/4','-1/4','3/4'],'u;v;-x/((x*x+z*z)*sqrt(x*x+z*z));-z/((x*x+z*z)*sqrt(x*x+z*z))','1/8')])
def symbolic():
    # Our DSL arithmetic only. Compute exact directional derivatives using direct
    # SymPy expression substitution; germs on single manifolds are flagged.
    import sympy as sp
    result={}
    for s in specs:
        n=s['id'];sy=sp.symbols('x:'+str(len(s['variables'])));e=dict(zip(s['variables'],sy));e.update({k:getattr(sp,k) for k in ('sin','cos','sqrt','exp','tanh','cosh')})
        for var,z in s['aux']:e[var]=sp.sympify(z,locals=e)
        fun=[sp.sympify(z,locals=e) for z in s['equations']];vv=observ(n,sy);d=[sp.factor(sum(a*sp.diff(i,j) for a,j in zip(fun,sy))) for i in vv]
        if n=='rayleigh-gradient-sphere':
            assert all(sp.cancel(ds/(vv[0]-1)).is_polynomial(*sy) and ds!=0 for ds in d);result[n]='sphere-only: excluded'
        else:assert all(ds==0 for ds in d),(n,d);result[n]=len(vv)
    return result
def kernel_invariant_check(f,n,x,h,tab):
    A,b=tab;s=len(b);K=[]
    def dot(u,v):
        a=observ(n,u);d=observ(n,v);z=observ(n,tuple(x+y for x,y in zip(u,v)))
        return tuple((q-w-r)/2 for q,w,r in zip(z,a,d))
    for row in A:
        z=tuple(v+h*sum(F(c)*k[i] for c,k in zip(row,K)) for i,v in enumerate(x));K.append(f(sum(F(c) for c in row)*h,z))
    z=tuple(v+h*sum(F(c)*k[i] for c,k in zip(b,K)) for i,v in enumerate(x));delta=tuple(v-u for v,u in zip(observ(n,z),observ(n,x)));diff=[F(0)]*len(delta)
    for i,j in itertools.product(range(s),repeat=2):
        a=F(b[i]*b[j]-(b[i]*A[i][j] if i>j else 0)-(b[j]*A[j][i] if j>i else 0));v=dot(K[i],K[j])
        for k in range(len(v)):diff[k]+=a*v[k]*h*h
    assert max(abs(u-v) for u,v in zip(delta,diff))<F('1e-42')*(1+max(map(abs,observ(n,x)))),(n,delta,diff)
def run(s):
    n=s['id']; cache=op.out/'cache'; cache.mkdir(exist_ok=True); chunk=cache/(n+'.json.gz')
    if chunk.exists(): return n,json.loads(gzip.decompress(chunk.read_bytes()))
    m=methods();mobs={};fail=[];pre=[];rr=[]
    with G.context(precision=208):
        x=tuple(map(num,s['x0']));f=compile_model(s);H=num(s['h'])
        if n!='rayleigh-gradient-sphere':kernel_invariant_check(f,n,x,H,m['Fehlberg 5']['tab'])
        nextx,_,_=ref(f,F(0),x,2*H);iv0=observ(n,x);assert all(u!=0 for u in iv0),(n,iv0)
        for name,mm in m.items():
            tb=qt(mm['tab'],208);v=[]
            for state,t in [(x,F(0)),(nextx,2*H)]:
                q0=observ(n,state)
                for div in (1,4,16):
                    h=H/div;new=fieldstep(f,t,state,h,tb,208,add=True);q=observ(n,new)
                    v.append([float(abs(a-b)/abs(c)) for a,b,c in zip(q,q0,iv0)])
            mobs[name]=v
        # A long-time component: all global invariants remain exact by identity,
        # so the exact reference value of every reported invariant is its start.
        # Compute high-precision reference states at the first + final coarse times.
        target=(1,8,32,128);refs={};u=x;t=F(0);worst=0
        for j in range(128):
            u,e,_=ref(f,t,u,H);worst=max(worst,e);t+=H
            if j+1 in target:refs[j+1]=u
        gross=check(f,F(0),x,128*H,refs[128])
        drift=max(abs(a-b) for a,b in zip(observ(n,refs[128]),iv0))
        assert gross<2e-9*(1+float(norm(refs[128]))) and drift<1e-25*(1+float(max(map(abs,iv0)))),(n,gross,str(drift))
        refs_info=dict(max_local_Taylor_difference=worst,endpoint_DOP853=gross,endpoint_exact_invariant_reference_drift=float(drift))
        # endpoint trajectory extension: 208/53/24/11 bits direct Butcher.
        # Keep matched R in the cheap local test; longitudinal sweep = original 26 + canonical p2 examples.
        for name,mm in m.items():
            if mm['group']=='matched R':continue
            for bits in (208,53,24,11):
                tb=qt(mm['tab'],bits)
                for div in (1,2):
                    h=H/div;y=x;k=0
                    try:
                        for j in range(128*div):
                            y=fieldstep(f,h*j,y,h,tb,bits,add=True);k=j+1
                            if not all(map(G.is_finite,y)) or max(map(abs,y))>F('1e30'):raise ArithmeticError('unbounded or non-finite')
                            if k%div==0 and k//div in refs:
                                Qv=observ(n,y);rr.append([name,bits,div,k//div,float(dif(y,refs[k//div])),*[float(abs(a-b)/abs(b)) for a,b in zip(Qv,iv0)]])
                    except (ArithmeticError,RuntimeError,ValueError) as e:fail.append([name,bits,div,k,str(e)])
    out=dict(initially_measured=mobs,trajectory=rr,truth=refs_info,failures=fail)
    tmp=chunk.with_suffix('.tmp'); tmp.write_bytes(gzip.compress(json.dumps(out,separators=(',',':')).encode(),mtime=0));tmp.replace(chunk)
    return n,out
def main():
    cert=symbolic();scores={n:pair_score(info) for n,info in methods().items()}
    out={'scores':scores,'symbolic_invariant_check':cert,'cases':{}}
    with ProcessPoolExecutor(max_workers=op.jobs) as po:
        for n,z in po.map(run,specs):
            out['cases'][n]=z;print(n,'rows',len(z['trajectory']),'fail',len(z['failures']),'refs',z['truth'],flush=True)
    with gzip.GzipFile(op.out/'invariants-results.json.gz','wb',mtime=0) as o:o.write(json.dumps(out,separators=(',',':')).encode())
if __name__=='__main__':main()
