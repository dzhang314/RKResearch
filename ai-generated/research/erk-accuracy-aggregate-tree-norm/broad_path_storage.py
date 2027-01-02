"""Blind fixed-step validation of absolute path cancellation vs actual errors.
Reuses frozen independent tableaux and existing application models.
"""
import gzip, json, math, importlib.util
from pathlib import Path
from itertools import combinations
from collections import defaultdict
from statistics import median
import gmpy2 as G
Q=G.mpq
F=G.mpfr
HERE=Path(__file__).resolve().parent
BASE=HERE.parent
ARCH=BASE/'erk-accuracy-memory-electrodiffusion-holdout'
BITS=(11,24,53,113)
HI=320

def module(name,path):
    sp=importlib.util.spec_from_file_location(name,path)
    mod=importlib.util.module_from_spec(sp);sp.loader.exec_module(mod)
    return mod

def models():
    d=module('domain_holdout',BASE/'erk-accuracy-measures-domain-holdout/systems.py')
    for n,domain,h,_,starts in d.specs:
        yield n,domain,Q(h.numerator,h.denominator),tuple(Q(x.numerator,x.denominator) for x in starts[0]),lambda t,y,n=n:d.f(n,y)
    a=module('analytic_holdout',BASE/'erk-accuracy-analytic-nonpolynomial-holdout/models.py')
    o=a.Ops(lambda x,y:F(x)/F(y),G.exp,G.sqrt,G.sin,G.log)
    for m in a.specs():
        n=m['id']
        yield n,m['domain'],Q(m['h']),tuple(map(Q,m['states'][0])),lambda t,y,n=n:a.field(n,t,y,o)

def table(z):return [[Q(v) for v in r] for r in z[0]],[Q(v) for v in z[1]]

def scores(A,b,p):
    z=[Q(1)]*len(b);v=z.copy();absolute=[];signed=[]
    for j in range(len(b)):
        absolute.append(sum(abs(w)*x for w,x in zip(b,z)))
        signed.append(sum(w*x for w,x in zip(b,v)))
        z=[sum(abs(w)*x for w,x in zip(r,z)) for r in A]
        v=[sum(w*x for w,x in zip(r,v)) for r in A]
    assert all(a>=abs(s) for a,s in zip(absolute,signed))
    return { 'B':float(sum(map(abs,b))),
      'K':float(max(sum(map(abs,r)) for r in A)),
      'paidPathMax':float(max(math.factorial(j+1)*v for j,v in enumerate(absolute[:p]))),
      'absPathSum':float(sum(absolute)),
      'gapProfile':[float(a-s) for a,s in zip(absolute,signed)] }

def residual(A,b):
    c=list(map(sum,A));ac=[sum(a*x for a,x in zip(r,c)) for r in A]
    return [abs(sum(b)-1),abs(2*sum(w*x for w,x in zip(b,c))-1),
            max(abs(3*sum(w*x*x for w,x in zip(b,c))-1),abs(6*sum(w*x for w,x in zip(b,ac))-1))]

def stepper(A,b,field,bits):
    """Direct Butcher increment, with optional exact-dyadic output-dot oracle."""
    with G.context(precision=bits):
        rows=[[(j,F(v)) for j,v in enumerate(r) if v] for r in A]
        out=[(j,F(v)) for j,v in enumerate(b) if v]
        c=[sum((v for j,v in r),F(0)) for r in rows]
    def step(y,h,n,oracle=False):
        with G.context(precision=bits):
            y=tuple(map(F,y));h=F(h);d=len(y)
            def comb(r,K):
                z=[F(0)]*d
                for j,v in r:z=[a+v*x for a,x in zip(z,K[j])]
                return [h*x for x in z]
            K=[]
            for i,r in enumerate(rows):
                Y=tuple(a+x for a,x in zip(y,comb(r,K))) if r else y
                K.append(field((n+c[i])*h,Y))
            inc=tuple(comb(out,K))
            if oracle:
                exact=tuple(h*F(sum(Q(v)*Q(K[j][i]) for j,v in out)) for i in range(d))
                return inc,exact
            return inc
    return step

def solve(A,b,start,field,h,steps,bits):
    step=stepper(A,b,field,bits)
    with G.context(precision=bits):
        y=tuple(map(F,start))
        for n in range(steps):y=tuple(a+x for a,x in zip(y,step(y,h,n)))
        assert all(G.is_finite(x) for x in y)
        return y

def err(a,b):
    with G.context(precision=HI):
        return float(max(abs(x-y) for x,y in zip(a,b)))

def main():
    meta={x['id']:x for x in json.loads((ARCH/'methods.json').read_text()) if x['order'] in (5,10,12)}
    tabs={x['id']:x['rounded'] for x in json.load(gzip.open(ARCH/'format-tables.json.gz','rt')) if x['id'] in meta}
    ms=list(models());rows=[];S={}
    for name,r in tabs.items():
        p=meta[name]['order'];A,b=table(r['320']);S[name]=scores(A,b,p);S[name]['family']=meta[name]['family'];S[name]['order']=p
        ref={}
        for n,dom,h,x,f in ms:
            u=solve(A,b,x,f,h,8,HI);w=solve(A,b,x,f,h,8,448)
            assert err(u,w)<1e-80,(name,n)
            ref[n]=u
        for q in BITS:
            a,z=table(r[str(q)]);rs=residual(a,z)
            for n,dom,h,x,f in ms:
                # 8 steps at the pre-existing application-specific step size.
                st=solve(a,z,x,f,h,8,HI);native=solve(a,z,x,f,h,8,q)
                # Initial-state rounding is isolated rather than counted as tableau error.
                with G.context(precision=q): xq=tuple(Q(F(v)) for v in x)
                ini=st if xq==x else solve(a,z,xq,f,h,8,HI)
                # Low-grade residual proxy at this h, normalized by units of roundoff.
                leak=sum(v*h**j for j,v in enumerate(rs))*2**q
                rows.append(dict(method=name,order=p,model=n,domain=dom,q=q,
                     storage=err(st,ref[n])*2**q,arithmetic=err(native,ini)*2**q,
                     initial=err(ini,st)*2**q,rounding=err(native,ref[n])*2**q,
                     leak=float(leak),r0=float(rs[0]*2**q),K0=meta[name]["format"][str(q)]["K0"]))
        print(name,len(rows),flush=True)
    output={'scores':S,'rows':rows}
    with gzip.GzipFile(HERE/'broad-path-storage.json.gz','wb',mtime=0) as f:f.write(json.dumps(output,separators=(',',':')).encode())
    summarize(output)

def summarize(data):
    # Compare methods only at the same order, ODE, and precision; exclude
    # same-family pairs. Give each such cell equal weight within order.
    cells=defaultdict(list)
    S=data['scores']
    for r in data['rows']:cells[r['order'],r['model'],r['q']].append(r)
    for p in sorted({x[0] for x in cells}):
        for goal in ('storage','arithmetic','rounding'):
            for metric in ('B','K','paidPathMax','absPathSum','leak','r0','K0'):
                hit=[];sq=[];base=[];domains=defaultdict(list)
                for c,rs in cells.items():
                    if c[0]!=p:continue
                    for a,b in combinations(rs,2):
                        if S[a['method']]['family']==S[b['method']]['family']:continue
                        u,v=a[goal],b[goal]
                        x,y=(a[metric],b[metric]) if metric in a else (S[a['method']][metric],S[b['method']][metric])
                        if u==v:continue
                        value=1 if (u-v)*(x-y)>0 else .5 if x==y else 0
                        hit.append(value);domains[a["domain"]].append(value)
                        if min(u,v,x,y)>0:
                            z=math.log(u/v);w=math.log(x/y)
                            sq.append((z-w)**2);base.append(z*z)
                print(p,goal,metric,len(hit),round(sum(hit)/len(hit),3),round(1-sum(sq)/sum(base),3) if sum(base)>0 else None,len(sq), "domainBalanced",round(sum(sum(v)/len(v) for v in domains.values())/len(domains),3))

if __name__=='__main__':main()
