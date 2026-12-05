"""Short prospective holdout on newly selected mechanisms, plus exact-flow audits."""
import sys,os,json,gzip,math,argparse
from pathlib import Path
from concurrent.futures import ProcessPoolExecutor
from collections import defaultdict
B=Path(__file__).resolve().parent
arg=argparse.ArgumentParser();arg.add_argument('--atlas',type=Path);arg.add_argument('--tables',type=Path);arg.add_argument('--jobs',type=int,default=3);arg.add_argument('--out',type=Path,default=B);a=arg.parse_args()
ap=a.atlas or (B.parent/'structure_atlas' if (B.parent/'structure_atlas').exists() else B.parent/'erk-accuracy-measures-application-atlas');tp=a.tables or (B.parent if (B.parent/'tables.py').exists() else B.parent/'erk-accuracy-measures-high-order-trajectory')
sys.path.insert(0,str(ap));sys.path.insert(0,str(tp))
import local as L,jet as J
from matched import fam,U
from tables import Q
import gmpy2 as G
F=G.mpfr
S=json.loads((B/'catalog.json').read_text())
L.S=S;L.BASE=a.out
def log(x):
    if not isinstance(x,J.J):return G.log(x)
    a=x.a;d=J.J([(k+1)*a[k+1] for k in range(len(a)-1)]+[0]);q=(d/x).a
    return J.J([G.log(a[0])]+[q[k-1]/k for k in range(1,len(a))])
J.fun['log']=log
standard=J.compile_model
def guarded(spec):
    ff=standard(spec);n=spec['id']
    def fun(t,y):
        if not any(isinstance(v,J.J) for v in y):
            if n=='lugre-friction-memory':assert y[1]>0
            if n=='capillary-bubble':assert y[0]>0
            if n=='stefan-moving-front':assert y[0]>0
            if n=='thin-film-mobility' or n=='fisher-rao-kl':assert min(y)>0
            if n=='projected-rank-one-matrix':assert y[0]>0
            if n=='noncommuting-matrix-square-root':assert y[0]>0 and y[2]>0 and y[0]*y[2]>y[1]**2
        return ff(t,y)
    return fun
L.compile_model=guarded
def exact(n,t,x):
    if n=='noncommuting-linear-time':return (G.exp(-t)+t*G.exp(2*t)/2,G.exp(2*t)/2)
    if n=='logistic-second-sensitivity':
        et=G.exp(t);x0=x[0];d=1+x0*(et-1);return x0*et/d,et/d**2,-2*et*(et-1)/d**3
    if n=='fisher-rao-kl':
        pi=[J.num(z) for z in ('1/4','3/8','1/4','1/8')];q=[p*G.exp(G.exp(-t)*G.log(v/p)) for p,v in zip(pi,x)];return tuple(z/sum(q) for z in q)
    if n=='noncommuting-matrix-square-root':
        a,b,d=x;v=G.exp(-t);A=2+v*(a*a+b*b-2);B=F(1)/4+v*((a+d)*b-F(1)/4);D=1+v*(b*b+d*d-1);r=G.sqrt(A*D-B*B);s=G.sqrt(A+D+2*r);return (A+r)/s,B/s,(D+r)/s
def readp(p):return json.loads(gzip.decompress(p.read_bytes()))
def womp(p,v):
    dst=p.with_suffix('.tmp');dst.write_bytes(gzip.compress(json.dumps(v,separators=(',',':')).encode(),mtime=0));dst.replace(p)
def run(i):
    s=S[i];n=s['id'];pth=a.out/'cache'/(n+'.json.gz');tp=a.out/'extra-cache';tp.mkdir(exist_ok=True);add=tp/(n+'.json.gz')
    if not pth.exists():L.run(i)
    if add.exists():return n,readp(add)
    extra={'matched':[],'exact_reference':[]}
    with G.context(precision=212):
        ff=guarded(s);x=tuple(map(J.num,s['x0']));H=J.num(s['h'])
        if n=='polygon-curvature-flow':
            pi=G.const_pi();m=len(x)//2;v=tuple(G.cos(2*pi*i/m) for i in range(m))+tuple(G.sin(2*pi*i/m) for i in range(m));r,_,_=L.ref(ff,F(0),v,3*H);tr=tuple(G.sqrt(1-6*H)*u for u in v);dr=L.dif(r,tr);assert dr<F('1e-35');extra['regular_polygon_exact']=float(dr)
        nxt,_,_=L.ref(ff,F(0),x,2*H)
        for reg,y in enumerate((x,nxt)):
            t=2*H*reg
            for div in (1,2):
                h=H/div;ref,_,_=L.ref(ff,t,y,h);iv=tuple(v-z for v,z in zip(ref,y));truth=exact(n,t+h,x)
                if truth is not None:
                    er=L.dif(truth,ref);assert er<F('1e-32')*(1+L.norm(truth)),(n,t+h,str(er));extra['exact_reference'].append([reg,div,float(er)])
                extra['matched'].append([reg,div,[[float(L.dif(L.fieldstep(ff,t,y,h,fam()[alpha,u][0],212),iv)) for u in U] for alpha in ('1/720','1/1000')]])
    womp(add,extra);return n,extra
def main():
    fam()
    with ProcessPoolExecutor(a.jobs) as p:obs=dict(p.map(run,range(len(S))))
    for n,v in obs.items():
        rows,ref,low,fail=readp(a.out/'cache'/(n+'.json.gz'));print(n,len(rows),len(low),len(fail),max(x[2] for x in ref),max(x[3] for x in ref),len(v['exact_reference']),flush=True)
    womp(a.out/'matched-local.json.gz',{'schema':'Each case: matched[regime,mesh divisor,2 alpha blocks (1/720 then 1/1000) of eight local increment RMS in u order]; exact_reference optional; regular polygon control optional.','u':U,'cases':obs})
if __name__=='__main__':main()
