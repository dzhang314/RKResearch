"""Disaggregate the arithmetic term in the broad fixed-step MPFR panel."""
from broad_path_storage import *

def main():
    meta={x['id']:x for x in json.loads((ARCH/'methods.json').read_text()) if x['order'] in (5,10,12)}
    tabs={x['id']:x['rounded'] for x in json.load(gzip.open(ARCH/'format-tables.json.gz','rt')) if x['id'] in meta}
    ms=list(models());rows=[];S={}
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
    with gzip.GzipFile(HERE/'broad-local-roundoff.json.gz','wb',mtime=0) as f:f.write(json.dumps(data,separators=(',',':')).encode())
    summarize(data)

def summarize(data):
    S=data['scores'];cells=defaultdict(list)
    for r in data['rows']:cells[r['order'],r['model'],r['q']].append(r)
    for p in (5,10,12):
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

if __name__=='__main__':main()
