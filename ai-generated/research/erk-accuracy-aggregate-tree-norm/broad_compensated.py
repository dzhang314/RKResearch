"""Fixed-horizon output compensation vs ordinary direct Butcher arithmetic."""
from broad_path_storage import *

def endpoint(step,x,h,N,q,comp,dot):
    with G.context(precision=q):
        y=tuple(map(F,x)); c=tuple(F(0) for _ in y)
        for n in range(N):
            v=step(y,h,n,dot)
            if dot:v=v[1]
            if comp:
                # Standard Kahan compensation, carried only between steps.
                v=tuple(u-r for u,r in zip(v,c))
                z=tuple(a+b for a,b in zip(y,v))
                c=tuple((b-a)-u for a,b,u in zip(y,z,v))
                y=z
            else:y=tuple(a+b for a,b in zip(y,v))
        return y

def main():
    meta={x['id']:x for x in json.loads((ARCH/'methods.json').read_text()) if x['order'] in (5,10,12)}
    tabs={x['id']:x['rounded'] for x in json.load(gzip.open(ARCH/'format-tables.json.gz','rt')) if x['id'] in meta}
    rows=[];S={}
    for name,r in tabs.items():
        p=meta[name]['order'];A,b=table(r['320']);S[name]={'family':meta[name]['family']}
        for model,dom,h,x,f in models():
            for N in (8,32):
                dt=h*8/N
                ideal=solve(A,b,x,f,dt,N,HI)
                for q in BITS:
                    a,z=table(r[str(q)])
                    with G.context(precision=q):xq=tuple(Q(F(v)) for v in x)
                    ini=solve(a,z,xq,f,dt,N,HI)
                    native=stepper(a,z,f,q)
                    kw={}
                    for mode,c,d in [('plain',False,False),('kahan',True,False),('dot',False,True),('both',True,True)]:
                        result=endpoint(native,xq,dt,N,q,c,d)
                        kw[mode]=err(result,ini)*2**q
                        kw[mode+'Total']=err(result,ideal)*2**q
                    m=meta[name]['format'][str(q)]
                    rows.append(dict(method=name,order=p,model=model,domain=dom,q=q,N=N,**kw,K0=m['K0'],stageEnergy=math.sqrt(m['stageEnergy'])))
        print(name,len(rows),flush=True)
    data={'scores':S,'rows':rows}
    with gzip.GzipFile(HERE/'broad-compensated.json.gz','wb',mtime=0) as f:f.write(json.dumps(data,separators=(',',':')).encode())
    summarize(data)

def summarize(data):
    cells=defaultdict(list)
    S=data['scores']
    for row in data['rows']:cells[row['order'],row['N'],row['model'],row['q']].append(row)
    for p in (5,10,12):
        for N in (8,32):
            rr=[r for r in data['rows'] if (r['order'],r['N'])==(p,N)]
            for suffix in ('','Total'):
                for goal in ('kahan','dot','both'):
                    k=goal+suffix;l='plain'+suffix
                    print(p,N,k,len(rr),sum(r[k]<r[l] for r in rr),sum(r[k]==r[l] for r in rr),round(median(r[k]/r[l] for r in rr if r[l]),3))
            for goal in ('plain','kahan','dot','both'):
                for metric in ('K0','stageEnergy'):
                    by=defaultdict(list);sse=base=0
                    for c,rs in cells.items():
                        if c[:2]!=(p,N):continue
                        for a,b in combinations(rs,2):
                            if S[a['method']]['family']==S[b['method']]['family']:continue
                            u,v,x,y=a[goal],b[goal],a[metric],b[metric]
                            if u!=v:by[a['domain']].append(.5 if x==y else float((u-v)*(x-y)>0))
                            if min(u,v,x,y)>0:
                                z=math.log(u/v);w=math.log(x/y);sse+=(z-w)**2;base+=z*z
                    print(p,N,goal,metric,round(sum(sum(v)/len(v) for v in by.values())/len(by),3),round(1-sse/base,3))
if __name__=='__main__':main()
