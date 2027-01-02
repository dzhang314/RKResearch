"""Disaggregate the arithmetic term in the broad fixed-step MPFR panel."""
from broad_path_storage import *

def spatial_models():
    m=module("spatial_holdout",BASE/'erk-accuracy-high-dimensional-holdout/models.py')
    for case in m.load():
        # Compile each unique monomial once per field evaluation; round
        # coefficients once per working precision. This is the polynomial
        # formulation from the pinned catalogue, not the alternate stencil.
        keys=sorted({k for row in case.rows for k in row})
        index={k:i for i,k in enumerate(keys)}
        cache={}
        def field(t,y,case=case,keys=keys,index=index,cache=cache):
            q=G.get_context().precision
            if q not in cache:
                cache[q]=[[(index[k],F(v)) for k,v in sorted(row.items())] for row in case.rows]
            z=tuple(y)+(t,)
            mono=[math.prod(z[j] for j in k) for k in keys]
            return tuple(sum((v*mono[j] for j,v in row),F(0)) for row in cache[q])
        yield case.id,case.domain,case.h,tuple(case.x0),field

def main(orders=(5,10,12), archive="broad-local-roundoff.json.gz", model_source=models):
    meta={x['id']:x for x in json.loads((ARCH/'methods.json').read_text()) if x['order'] in orders}
    tabs={x['id']:x['rounded'] for x in json.load(gzip.open(ARCH/'format-tables.json.gz','rt')) if x['id'] in meta}
    ms=list(model_source());rows=[];S={}
    for name,r in tabs.items():
        p=meta[name]['order'];A,b=table(r['320']);S[name]=scores(A,b,p);S[name]['family']=meta[name]['family']
        for model,dom,h,x,f in ms:
            reference=stepper(A,b,f,HI)
            with G.context(precision=HI):
                states=[];y=tuple(map(F,x))
                for n in range(8):
                    states.append(y)
                    y=tuple(a+v for a,v in zip(y,reference(y,h,n)))
            for q in BITS:
                a,z=table(r[str(q)])
                native=stepper(a,z,f,q);stored=stepper(a,z,f,HI)
                sums=defaultdict(float);wins=0
                for n,state in enumerate(states):
                    with G.context(precision=q):
                        yq=tuple(Q(F(v)) for v in state)
                        inc,dot=native(yq,h,n,True)
                        out=tuple(F(y)+v for y,v in zip(yq,inc))
                    with G.context(precision=HI):
                        hi=stored(yq,h,n)
                        di=[(a-b)*2**q for a,b in zip(inc,hi)]
                        dd=[(a-b)*2**q for a,b in zip(inc,dot)]
                        ds=[(a-b)*2**q for a,b in zip(dot,hi)]
                        da=[(F(o)-F(y)-a)*2**q for o,y,a in zip(out,yq,inc)]
                        whole=[u+v for u,v in zip(di,da)]
                        ee=lambda v:float(sum(w*w for w in v)/len(v))
                        for label,v in [('increment',di),('outputDot',dd),('exactDotIncrement',ds),('stateAdd',da),('fullLocal',whole)]:
                            sums[label]+=ee(v)
                        wins+=ee(ds)<ee(di)
                m=meta[name]['format'][str(q)]
                rows.append(dict(method=name,order=p,model=model,domain=dom,q=q,
                    **{k:math.sqrt(v/8) for k,v in sums.items()},dotWins=wins,
                    K0=m['K0'],outEnergy=math.sqrt(m['outEnergy']),stageEnergy=math.sqrt(m['stageEnergy'])))
        print(name,len(rows),flush=True)
    data={'scores':S,'rows':rows}
    with gzip.GzipFile(HERE/archive,'wb',mtime=0) as f:f.write(json.dumps(data,separators=(',',':')).encode())
    summarize(data)
    modest_weight_summary(data)

def summarize(data):
    S=data['scores'];cells=defaultdict(list)
    for r in data['rows']:cells[r['order'],r['model'],r['q']].append(r)
    for p in sorted({r["order"] for r in data["rows"]}):
        rr=[x for x in data['rows'] if x['order']==p]
        print('order',p,'cells',len(rr),'stateAdditionDominates',sum(r['stateAdd']>r['increment'] for r in rr),'exactDotRmsWins',sum(r['exactDotIncrement']<r['increment'] for r in rr),'stepWins',sum(r['dotWins'] for r in rr))
        for goal in ('increment','outputDot','exactDotIncrement','stateAdd','fullLocal'):
            for metric in ('B','K','paidPathMax','absPathSum','K0','outEnergy','stageEnergy'):
                by=defaultdict(list);sse=base=0;n=0
                for c,rs in cells.items():
                    if c[0]!=p:continue
                    for a,b in combinations(rs,2):
                        if S[a['method']]['family']==S[b['method']]['family']:continue
                        u,v=a[goal],b[goal];x,y=(a[metric],b[metric]) if metric in a else (S[a['method']][metric],S[b['method']][metric])
                        if u!=v:by[a['domain']].append(.5 if x==y else float((u-v)*(x-y)>0))
                        if min(u,v,x,y)>0:
                            z=math.log(u/v);w=math.log(x/y);sse+=(z-w)**2;base+=z*z;n+=1
                score=sum(sum(v)/len(v) for v in by.values())/len(by)
                print(p,goal,metric,round(score,3),round(1-sse/base,3) if base else None,n)

def modest_weight_summary(data):
    """Descriptive sensitivity analysis, not a fitted cutoff or new score."""
    S=data['scores'];cells=defaultdict(list)
    for r in data['rows']:cells[r['order'],r['model'],r['q']].append(r)
    for p in sorted({r['order'] for r in data['rows']}):
        for cap in (2,5,math.inf):
            by=defaultdict(list);sse=base=0;n=0
            for c,rs in cells.items():
                if c[0]!=p:continue
                for a,b in combinations(rs,2):
                    sa,sb=S[a['method']],S[b['method']]
                    if sa['family']==sb['family'] or max(sa['B'],sb['B'])>cap:continue
                    u,v=a['exactDotIncrement'],b['exactDotIncrement']
                    x,y=a['stageEnergy'],b['stageEnergy']
                    if u!=v:by[a['domain']].append(.5 if x==y else float((u-v)*(x-y)>0))
                    if min(u,v,x,y)>0:
                        z=math.log(u/v);w=math.log(x/y);sse+=(z-w)**2;base+=z*z;n+=1
            if by:print("modest weight",p,cap,round(sum(sum(v)/len(v) for v in by.values())/len(by),3),
                        round(1-sse/base,3) if base else None,n)

if __name__=='__main__':
    import sys
    if sys.argv[1:]==['holdout']:
        main((4,6,7,8,9), "broad-local-roundoff-holdout.json.gz")
    elif sys.argv[1:]==['spatial']:
        main((5,10,12), "broad-local-roundoff-spatial.json.gz", spatial_models)
    elif sys.argv[1:]:
        raise SystemExit("usage: broad_local_roundoff.py [holdout|spatial]")
    else:main()
