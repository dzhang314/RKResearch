"""Local Tier 1: 26 tableaux, two flow states, two step sizes, three binary precisions."""
from pathlib import Path
import sys,math,json,gzip,hashlib,statistics,argparse
from concurrent.futures import ProcessPoolExecutor
BASE=Path(__file__).resolve().parent
for c in (BASE.parent,BASE.parent/'erk-accuracy-measures-high-order-trajectory'):
    if (c/'tables.py').is_file():sys.path.insert(0,str(c));break
from jet import *
from tables import load
import numpy as np
from scipy.integrate import solve_ivp
S=json.loads((BASE/'catalog.json').read_text())
COL=['id','method','regime','mesh','bits','trunc','coeff','init','arith','total','cert_floor']
def norm(v):return G.sqrt(sum(a*a for a in v)/len(v))
def dif(u,v):return norm([a-b for a,b in zip(u,v)])
def qt(tab,p):
    with G.context(precision=p):return tuple(tuple((j,G.mpq(G.mpfr(a))) for j,a in enumerate(row) if a) for row in tab[0]),tuple((j,G.mpq(G.mpfr(b))) for j,b in enumerate(tab[1]) if b)
def fieldstep(f,t,y,h,tab,bits,add=False):
    with G.context(precision=bits):
        A,b=tab;d=len(y);Z=G.mpfr(0);y=tuple(G.mpfr(v) for v in y);h=G.mpfr(h);t=G.mpfr(t);K=[]
        def comb(row):
            v=[Z]*d
            for j,c in row:
                a=G.mpfr(c);v=[q+a*w for q,w in zip(v,K[j])]
            return tuple(h*q for q in v)
        for row in A[:max(j for j,z in b)+1]:
            z=tuple(q+v for q,v in zip(y,comb(row))) if row else y
            c=sum((G.mpfr(c) for j,c in row),Z);K.append(f(t+h*c,z))
        v=comb(b)
        return tuple(z+i for z,i in zip(y,v)) if add else v
def ref(f,t,y,h):
    for sub in (1,2,4,8,16):
        with G.context(precision=176):
            u=y
            for j in range(sub):u=taylor(f,t+h*j/sub,u,h/sub,23)
        with G.context(precision=238):
            v=y
            for j in range(2*sub):v=taylor(f,t+h*j/(2*sub),v,h/(2*sub),34)
            diff=dif(u,v)
        if G.is_finite(diff) and diff<=G.mpfr('1e-31')*(1+norm(v)):return v,float(diff),sub
    raise RuntimeError(('no high-precision Taylor reference',str(diff)))
def check(f,t,y,h,truth):
    with G.context(precision=80):
        yy=np.array(y,float);sol=solve_ivp(lambda z,x:np.array(f(G.mpfr(float(z)),tuple(G.mpfr(float(v)) for v in x)),float),(float(t),float(t+h)),yy,method='DOP853',rtol=5e-14,atol=2e-16)
        assert sol.success
        return float(np.linalg.norm(sol.y[:,-1]-np.array(truth,float))/math.sqrt(len(y)))
def run(i):
    s=S[i];f=compile_model(s);methods=load();rows=[];refinfo=[];hits=[];fails=[]
    with G.context(precision=212):
        x=tuple(map(num,s['x0']));H=num(s['h']);t0=G.mpfr(0)
        y1,delta,sub=ref(f,t0,x,2*H)
        for reg,t,y in [(0,t0,x),(1,2*H,y1)]:
            for div in (1,2):
                h=H/div;v,diff,sub=ref(f,t,y,h);nd=check(f,t,y,h,v)
                assert nd<1e-10*(1+float(norm(v))),(s['id'],nd)
                refinfo.append([reg,div,diff,nd,sub]);iv=[u-w for u,w in zip(v,y)]
                for name,m in methods.items():
                    tab=m['tab'];hi=fieldstep(f,t,y,h,qt(tab,208),208)
                    tr=dif(hi,iv)
                    for q in (11,24,53):
                        with G.context(precision=q):yq=tuple(G.mpfr(vv) for vv in y)
                        tp=qt(tab,q)
                        cf=fieldstep(f,t,y,h,tp,208);ini=fieldstep(f,t,yq,h,tp,208) if yq!=y else cf;lo=fieldstep(f,t,yq,h,tp,q)
                        err=[float(tr),float(dif(cf,hi)),float(dif(ini,cf)),float(dif(lo,ini)),float(dif(lo,iv))]
                        if all(math.isfinite(v) for v in err):
                            below=tr<=64*(diff+G.mpfr('1e-59')*(1+norm(v)))
                            rows.append([s['id'],name,reg,div,q,*err,int(below)])
                            if below:hits.append([name,reg,div,q])
                        else:fails.append([name,reg,div,q,'nonfinite increment'])
    cache=BASE/'cache';cache.mkdir(exist_ok=True)
    with gzip.GzipFile(cache/(s['id']+'.json.gz'),'wb',mtime=0) as file:file.write(json.dumps([rows,refinfo,hits,fails],separators=(',',':')).encode())
    return s['id'],len(rows),len(hits),len(fails),max(x[2] for x in refinfo),max(x[3] for x in refinfo)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--workers',type=int,default=3);p.add_argument('--ids',nargs='*');op=p.parse_args()
    ii=[j for j,s in enumerate(S) if not op.ids or s['id'] in op.ids]
    with ProcessPoolExecutor(max_workers=op.workers) as po:
        futures={j:po.submit(run,j) for j in ii};bad=[]
        for j,fx in futures.items():
            try:print(*fx.result(),flush=True)
            except Exception as e:
                print('FAILED',S[j]['id'],repr(e),flush=True);bad.append(S[j]['id'])
        if bad:raise SystemExit(1)
