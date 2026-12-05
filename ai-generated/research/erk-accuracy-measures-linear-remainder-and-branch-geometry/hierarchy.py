#!/usr/bin/env python3
"""Intrinsic chain and branching defect profiles from exact rational tableaux.
Usage: python hierarchy.py /path/to/benchmark /path/to/ai-generated/research
The benchmark directory supplies tables.py and published-tableaux.json."""
import sys,json,math,importlib.util
from functools import lru_cache as cache
from pathlib import Path
from collections import Counter
import gmpy2 as G
Q=G.mpq
@cache(None)
def size(t):return 1+sum(map(size,t))
@cache(None)
def trees(n):
    if n==1:return ((),)
    prev=[t for k in range(1,n) for t in trees(k)]
    def part(r,i):
        if not r:yield ()
        for j in range(i,len(prev)):
            z=prev[j];k=size(z)
            if k>r:break
            for tt in part(r-k,j):yield (z,)+tt
    return tuple(part(n-1,0))
@cache(None)
def fac(t):return size(t)*math.prod(map(fac,t))
@cache(None)
def sym(t):return math.prod(map(sym,t))*math.prod(math.factorial(v) for v in Counter(t).values())
@cache(None)
def height(t):return 1+max(map(height,t),default=0)
@cache(None)
def arity(t):return max((len(t),*map(arity,t)))
@cache(None)
def branch(t):return int(len(t)>=2)+sum(map(branch,t))
def weights(T):
    A,b=T;s=len(b)
    aa=[[(j,Q(v)) for j,v in enumerate(row) if v] for row in A];bb=[(i,Q(v)) for i,v in enumerate(b) if v]
    @cache(None)
    def phi(t):
        if not t:return (Q(1),)*s
        vs=[ap(x) for x in t]
        return tuple(math.prod(v[i] for v in vs) for i in range(s))
    @cache(None)
    def ap(t):
        v=phi(t)
        return tuple(sum(x*v[j] for j,x in row) for row in aa)
    return lambda t:sum((w*phi(t)[i] for i,w in bb),Q(0))
def compare_roots(a,b):
    # a=(q,k) denotes the nonnegative real kth root of rational q.
    x=a[0]**b[1];y=b[0]**a[1]
    return (x>y)-(x<y)
def active_lines(profile):
    active=[]
    for j,d in enumerate(profile):
        if not d:continue
        lo=(Q(0),1);hi=(Q(1),1)
        for k,c in enumerate(profile):
            if not c:continue
            if k<j:
                r=(c/d,j-k)
                if compare_roots(lo,r)<0:lo=r
            elif k>j:
                r=(d/c,k-j)
                if compare_roots(hi,r)>0:hi=r
        if compare_roots(lo,hi)<0:active.append(j)
    return active
def exact_chain(T,p):
    A,b=T;s=len(b);ones=[Q(1)]*s;v=ones;out=[Q(1)]
    for k in range(1,s+1):
        out.append(sum((Q(w)*x for w,x in zip(b,v)),Q(0)))
        v=[sum(Q(a)*v[j] for j,a in enumerate(row) if a) for row in A]
    while len(out)>1 and not out[-1]:out.pop()
    assert all(out[k]==Q(1,math.factorial(k)) for k in range(p+1))
    rr=[out[k]*math.factorial(k)-1 for k in range(p+1,len(out))]
    l=next((k for k,r in enumerate(rr,p+1) if r),len(out))-1
    first=rr[l-p] if l-p<len(rr) else Q(-1)
    # Exact rational finite corrections to Taylor-p truncation (normalize by common tail).
    delta1=sum((abs(r)-1)/math.factorial(k) for k,r in enumerate(rr,p+1))
    delta2=sum((r*r-1)/math.factorial(k)**2 for k,r in enumerate(rr,p+1))
    deltaF=sum((r*r-1)/math.factorial(k) for k,r in enumerate(rr,p+1))
    with G.context(precision=192):
        t1=sum(G.mpfr(Q(1,math.factorial(k))) for k in range(p+1,160))
        t2=sum(G.mpfr(Q(1,math.factorial(k)**2)) for k in range(p+1,160))
        a1=1+G.mpfr(delta1)/t1;a2=G.sqrt(1+G.mpfr(delta2)/t2);gf=G.sqrt(1+G.mpfr(deltaF)/t1)
    return out,rr,l,first,delta1,delta2,deltaF,a1,a2,gf
def exact_profile(T,p):
    n=p+1;W=weights(T);ts=trees(n)
    branchmax=[Q(0)]*((n-1)//2+1);branchmass=branchmax[:];branchgauss=branchmax[:]
    aritymax=[Q(0)]*n;heightmax=[Q(0)]*(n+1)
    for t in ts:
        d=W(t)-Q(1,fac(t));r=fac(t)*abs(d);a=arity(t);k=branch(t);h=height(t)
        assert h<=n-k and k<=(n-1)//2
        branchmax[k]=max(branchmax[k],r);aritymax[a]=max(aritymax[a],r);heightmax[h]=max(heightmax[h],r)
        branchmass[k]+=abs(d)/sym(t);branchgauss[k]+=d*d/sym(t)
    out,rr,l,first,d1,d2,dF,v1,v2,gf=exact_chain(T,p)
    assert branchmax[0]==abs(rr[0] if rr else Q(-1))
    # Unit choice is explicit. These norms use no fitted parameters.
    return dict(order=p,stages=len(T[1]),linear_order=l,linear_degree=len(out)-1,firstLinearRelative=str(abs(first)),linearSignature=list(map(str,out)),
                chainCorrectionL1=str(d1),chainCorrectionH2square=str(d2),chainCorrectionFock2=str(dF),
                linearTailL1=float(v1),linearTailH2=float(v2),linearTailFock=float(gf),
                chainRelative=float(branchmax[0]),oneBranch=float(branchmax[1]),allBranch=float(max(branchmax[1:])),
                manyBranch=float(max(branchmax[2:],default=0)),relativeMax=float(max(branchmax)),
                branchMax=list(map(str,branchmax)),branchMass=list(map(str,branchmass)),branchGauss2=list(map(str,branchgauss)),
                arityMax=list(map(str,aritymax)),heightMax=list(map(str,heightmax)),activeWeakBranch=active_lines(branchmax))
def make_reports(inventory):
    P={m:{**exact_profile(t,p),'family':f} for m,p,t,f in inventory}
    for p in sorted({d['order'] for d in P.values()}):
        rp={m:d for m,d in P.items() if d['order']==p}
        v=list(rp.values());num=len(v)
        print('p',p,'N',num,'linear order gain',sum(d['linear_order']>p for d in v),'distinct stability polynomials',len(set(tuple(d['linearSignature']) for d in v)))
        print('  all-tree=chain',sum(Q(d['branchMax'][0])==max(map(Q,d['branchMax'])) for d in v),
              'branchmax=one branch',sum(Q(d['branchMax'][1])==max(map(Q,d['branchMax'][1:])) for d in v),
              'branch 2+ on weak-nonlinearity envelope',sum(any(k>=2 for k in d['activeWeakBranch']) for d in v))
        keys=['chainCorrectionL1','chainCorrectionH2square','chainCorrectionFock2']
        for k in keys:
            changed=ties=0;pair_count=0
            import itertools
            for a,b in itertools.combinations(v,2):
                if a['family']==b['family'] or a['linearSignature']==b['linearSignature']:continue
                pair_count+=1
                d0=Q(a['branchMax'][0])-Q(b['branchMax'][0]);dk=Q(a[k])-Q(b[k])
                if d0*dk<0:changed+=1
                elif not d0 and dk:ties+=1
            print('  ',k,'reversed strict principal ranks',changed,'nonidentical principal ties resolved',ties,'/',pair_count,'between-family unequal stability pairs')
        for m,d in rp.items():
            print(' ',m, 'lin',d['linear_order'],'D0',float(Q(d['branchMax'][0])),'D1',d['oneBranch'],'D>=2',d['manyBranch'],
                  'U1/H2/Fock',*[round(d[k],6) for k in ('linearTailL1','linearTailH2','linearTailFock')],'active',d['activeWeakBranch'])
    return P
def load_benchmark(base):
    sys.path.insert(0,str(base));import tables
    return [(m,d['p'],d['tab'],d['family']) for m,d in tables.load().items()]
def load_prior(root):
    for x in ('erk-roundoff-mpfr-precision-sweep','erk-accuracy-measures-first-comparison','erk-accuracy-measures-domain-holdout'):
        sys.path.insert(0,str(root/x))
    import broad_study as st
    return [(m,p,t,m.split('=')[0] if '=' in m else m) for m,(p,t) in st.suite.items()]
if __name__=='__main__':
    base=Path(sys.argv[1]).resolve()
    b=make_reports(load_benchmark(base));Path('new-profiles.json').write_text(json.dumps(b,sort_keys=True,indent=1)+'\n')
    if len(sys.argv)>2:
        p=make_reports(load_prior(Path(sys.argv[2]).resolve()));Path('prior-profiles.json').write_text(json.dumps(p,sort_keys=True,indent=1)+'\n')
