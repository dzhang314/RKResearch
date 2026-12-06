#!/usr/bin/env python3
"""Freeze exact prior tableau inputs, certified coefficient roundings and scores."""
import argparse,sys,math,json,gzip,hashlib,importlib.util
from pathlib import Path
from functools import cache
from program import Q,G,arb,ctx,cv,read,dump,BASE
from collections import Counter
BITS=(11,24,53,113,320)

def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def import_file(name,path):
    spec=importlib.util.spec_from_file_location(name,path);m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m);return m

def broad(name,old):
    s=(name+' '+old).lower()
    if 'fehlberg' in s:return 'Fehlberg'
    if 'verner' in s or 'dverk' in s or name=='CV8':return 'Verner'
    if 'butcher' in s:return 'Butcher'
    if 'dormand' in s:return 'Dormand family'
    if 'huta' in s:return 'Huta'
    if 'hairer' in s or 'ono' in s:return 'Hairer–Ono'
    if 'tsitouras' in s or 'tsitpap' in s:return 'Tsitouras–Papakostas'
    if 'he-huang' in s or 'hehuang' in s:return 'He–Huang QD'
    if 'feagin' in s:return 'Feagin'
    if 'curtis' in s:return 'Curtis'
    return old

def rscore(m,T,tree):
    A,b=T;p=m['p'];n=len(b);nz=[[(j,v)for j,v in enumerate(r)if v]for r in A]
    @cache
    def phi(t):return [math.prod(row)for row in zip(*(av(c)for c in t))]if t else [Q(1)]*n
    @cache
    def av(t):
        z=phi(t);return [sum(v*z[j]for j,v in r)for r in nz]
    def w(t):return sum(a*v for a,v in zip(b,phi(t)))
    paid=0
    for i in range(1,p+1):
        for t in tree.trees(i):assert w(t)*tree.fac(t)==1;(None)
        paid+=len(tree.trees(i))
    rr=[w(t)*tree.fac(t)-1 for t in tree.trees(p+1)];e=[r/(tree.fac(t)*tree.sym(t))for r,t in zip(rr,tree.trees(p+1))]
    assert any(rr)
    def norms(a):return {'L1':float(sum(map(abs,a))),'L2':math.sqrt(float(sum(x*x for x in a))),'Linf':float(max(map(abs,a)))}
    z=[Q(1)]*n;R=[Q(1)];ell=None;first=None
    for j in range(1,n+2):
        r=sum(a*x for a,x in zip(b,z));R.append(r)
        if ell is None and r*math.factorial(j)!=1:ell=j-1;first=float(r*math.factorial(j)-1)
        z=[sum(v*z[i]for i,v in row)for row in nz]
    return dict(order=p,stages=n,exactOrdersVerified=paid,conventionalNorms=norms(e),relativeNorms=norms(rr),linearOrder=ell,firstChainRelativeFloat=first)

def rounded_score(T,q):
    A,b=T;s=len(b);c=[sum(row)for row in A];d=[sum(a*c[j]for j,a in enumerate(row))for row in A]
    E=[(sum(b)-1,), (sum(a*x for a,x in zip(b,c))-Q(1,2),),
       (sum(a*x for a,x in zip(b,d))-Q(1,6),(sum(a*x*x for a,x in zip(b,c))-Q(1,3))/2)]
    k=next(i+1 for i,v in enumerate(E)if any(v));mag=max(map(abs,E[k-1]))*2**q
    def ispow(v):
        v=abs(v);return v and int(v.numerator)&(int(v.numerator)-1)==0 and int(v.denominator)&(int(v.denominator)-1)==0
    nonzero=[x for x in b if x];p=Q(0);ss=Q(0)
    for i,x in enumerate(nonzero):p+=x;ss+=p*p if i else 0
    out=sum(x*x for x in b if x and not ispow(x))+ss
    store=sum(x*x for x in b);stage=sum(x*x for x,r in zip(b,A)if any(r))
    return dict(leadingGrade=k,leadingMagnitude=float(mag),outEnergy=float(out),stageEnergy=float(stage),storeEnergy=float(store),K0=math.sqrt(float(out+stage+store)))

def ep(z):
    m,e=z.man_exp();return Q(str(m))*Q(2)**int(e)

def freeze_method(name,meta,ring,T,scores,source):
    # Every coefficient is either an exact rational or has an enclosing Arb
    # interval at fixed precision. Endpoint rounding must agree in each format.
    ctx.prec=448;basis=ring.arb_basis()if ring else None
    fallback=0;rounded={q:[[],[]]for q in BITS};intervals=[[],[]]
    def one(a):
        nonlocal fallback
        if ring:a0=a[0];rat=not any(a[1:])
        else:a0=a;rat=True
        if rat:
            x=Q(a0);ival=str(x);rr={}
            for q in BITS:
                with G.context(precision=q):rr[q]=str(Q(G.mpfr(x)))
        else:
            v=ring.evaluate(a,basis);lo,hi=ep(v.lower()),ep(v.upper());ival=[str(lo),str(hi)];rr={}
            for q in BITS:
                with G.context(precision=q):l,r=Q(G.mpfr(lo)),Q(G.mpfr(hi))
                if l!=r:l=ring.dyadic_round(a,q);fallback+=1
                rr[q]=str(l)
        return ival,rr
    for row in T[0]:
        r=[];rr={q:[]for q in BITS}
        for x in row:
            a,b=one(x);r.append(a)
            for q in BITS:rr[q].append(b[q])
        intervals[0].append(r)
        for q in BITS:rounded[q][0].append(rr[q])
    for x in T[1]:
        a,b=one(x);intervals[1].append(a)
        for q in BITS:rounded[q][1].append(b[q])
    # Check format-specific score definitions against prior frozen scores on
    # formats that have the same elementary-error normalization.
    formats={}
    for q in BITS[:-1]:
        A,b=rounded[q];formats[str(q)]=rounded_score((tuple(tuple(map(Q,r))for r in A),tuple(map(Q,b))),q)
        old=scores.get('format',{}).get(str(q))
        if old:
            assert old['leadingGrade']==formats[str(q)]['leadingGrade'],(name,q,'leading grade')
            assert math.isclose(float(Q(old['leadingMagnitude'])),formats[str(q)]['leadingMagnitude'],rel_tol=1e-13), (name,q,'leading magnitude',old['leadingMagnitude'],formats[str(q)])
            assert math.isclose(old['K0'],formats[str(q)]['K0'],rel_tol=1e-13),(name,q,'K0')
    m=dict(id=name,order=scores['order'],stages=scores['stages'],family=broad(name,meta['family']),source=source,sourceFamily=meta['family'],
      conventionalNorms=scores['conventionalNorms'],relativeNorms=scores['relativeNorms'],linearOrder=scores['linearOrder'],
      chainRelative=abs(scores['firstChainRelativeFloat']),format=formats,coefficientType='exact rational'if ring is None or not ring.names else 'certified algebraic',
      exactInputLabel=meta.get('group','published exact reconstruction'),roundingFallbacks=fallback)
    return m,dict(id=name,intervals=intervals,rounded={str(q):t for q,t in rounded.items()})

def prepare(root):
    root=Path(root);ext=root/'erk-accuracy-external-exact-high-orders';sys.path.insert(0,str(ext))
    from algebra import load
    prior=import_file('baseline_tableaux',root/'erk-accuracy-measures-high-order-trajectory/tables.py')
    entries=[];inputs={}
    def use(p):
        inputs[str(p.relative_to(root))]=sha(p);return read(p)
    # The exact published p5–8 rational output formulas, no new reconstructed
    # method count or extrapolation pedigrees in the primary panel.
    use(root/'erk-accuracy-measures-high-order-trajectory/published-tableaux.json')
    inputs['erk-accuracy-measures-high-order-trajectory/tables.py']=sha(root/'erk-accuracy-measures-high-order-trajectory/tables.py')
    inputs['erk-accuracy-measures-high-order-trajectory/SHA256SUMS']=sha(root/'erk-accuracy-measures-high-order-trajectory/SHA256SUMS')
    for n,m in prior.load().items():
        if m['group']!='published':continue
        entries.append((n,m,None,m['tab'],rscore(m,m['tab'],prior),'erk-accuracy-measures-high-order-trajectory'))
    for n,T in [('Classical RK4',prior.table([[],['1/2'],[0,'1/2'],[0,0,1]],['1/6','1/3','1/3','1/6'])),
                ('Three-eighths RK4',prior.table([[],['1/3'],['-1/3',1],[1,-1,1]],['1/8','3/8','3/8','1/8']))]:
        m=dict(p=4,family=n,group='classical');entries.append((n,m,None,T,rscore(m,T,prior),'literal classical formula'))
    # Exact radical/arithmetic source packets. Their all-tree order proofs are
    # reused by input hash, not repeated here; signed series are checked per IVP.
    bundles=[('erk-accuracy-external-exact-high-orders','external-tables.json','scores.json.gz'),
      ('erk-accuracy-he-huang-qd-exact-reconstruction','qd-exact-tables.json','qd-scores.json.gz'),
      ('erk-accuracy-hairer-ono-curtis-exact-reconstruction','exact-tables.json','interval-scores10.json.gz'),
      ('erk-accuracy-hairer-ono-curtis-exact-reconstruction','exact-tables-curtis.json','scores-curtis.json.gz'),
      ('erk-accuracy-hairer-ono-curtis-exact-reconstruction','exact-tables12.json','scores12.json.gz'),
      ('erk-accuracy-baker-exact-reconstruction','exact-tables.json.gz','scores.json.gz'),
      ('erk-accuracy-feagin-exact-reconstruction','feagin-exact-tables.json','feagin-scores.json.gz'),
      ('erk-accuracy-feagin-exact-reconstruction','feagin12-exact-tables.json','feagin12-interval-scores.json.gz')]
    for d,tn,sn in bundles:
        D=use(root/d/tn);S=use(root/d/sn)
        inputs[d+'/SHA256SUMS']=sha(root/d/'SHA256SUMS')
        for n,z in D.items():
            if z.get('kind')=='quadratic-cubic':
                sys.path.insert(0,str(root/d));from mixed import mixed_load
                ring,T=mixed_load(z)
            else:ring,T=load(z)
            m=dict(family=S[n]['family'],group=S[n].get('group','exact published reconstruction'))
            entries.append((n,m,ring,T,S[n],d))
    assert len({x[0]for x in entries})==len(entries)
    # Pin exact proof readers as well as the coefficient / score files.
    for f in [ext/'algebra.py',ext/'core.py',root/'erk-accuracy-feagin-exact-reconstruction/mixed.py',root/'erk-accuracy-feagin-exact-reconstruction/feagin.py',root/'erk-accuracy-he-huang-qd-exact-reconstruction/qd.py']:
        inputs[str(f.relative_to(root))]=sha(f)
    meta=[];tabs=[]
    for e in entries:
        m,t=freeze_method(*e);meta.append(m);tabs.append(t);print(m['id'],m['order'],m['stages'],m['family'],'fallback',m['roundingFallbacks'],flush=True)
    dump(BASE/'methods.json',meta);dump(BASE/'format-tables.json.gz',tabs)
    dump(BASE/'tableau-inputs.json',dict(hashes=inputs,orders=dict(Counter(m['order']for m in meta)),familiesByOrder={str(p):len({m['family']for m in meta if m['order']==p})for p in sorted({m['order']for m in meta})},scope='Prior exact verified formulas reused by hashes, no new published family or new Lean proof claim. Exact source reconstruction labels retained. Round-to-nearest MPFR and Arb endpoint agreement for all algebraic coefficients.'))
    print('total',len(meta),Counter(m['order']for m in meta),flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--source',type=Path,required=True);a=p.parse_args();prepare(a.source)
