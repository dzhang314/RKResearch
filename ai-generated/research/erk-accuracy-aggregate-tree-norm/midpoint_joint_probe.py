"""Matched-work controls for the exact joint midpoint frontier."""
from compare_high_order import *
from pareto_probe import cast

def extra_systems():
    return [
        ("nonnormal-jordan",[0,1],lambda t,y:[-y[0]+8*y[1],-y[1]],
         lambda t:[8*t*mp.exp(-t),mp.exp(-t)]),
        ("riccati",[0],lambda t,y:[1+y[0]**2],lambda t:[mp.tan(t)]),
        ("bilinear-transfer",[mp.mpf(3)/4,mp.mpf(1)/4],
         lambda t,y:[-y[0]*y[1],y[0]*y[1]],
         lambda t:[1-1/(1+3*mp.exp(-t)),1/(1+3*mp.exp(-t))]),
        ("exponential-state",[0],lambda t,y:[mp.exp(-y[0])],lambda t:[mp.log1p(t)]),
        ("nonautonomous-quadratic",[1],lambda t,y:[(1+t)*y[0]**2],
         lambda t:[1/(1-t-t*t/2)]),
        ("pendulum-separatrix",[0,2],lambda t,y:[y[1],-mp.sin(y[0])],
         lambda t:[4*mp.atan(mp.exp(t))-mp.pi,2/mp.cosh(t)]),
        ("affine-forcing",[0],lambda t,y:[-y[0]+mp.sin(t)],
         lambda t:[(mp.sin(t)-mp.cos(t)+mp.exp(-t))/2])
    ]

def prepare(A,b,q,storage):
    with mp.workprec(q):
        aa=[[(j,stored(x,q) if storage else x) for j,x in enumerate(row) if x] for row in A]
        c=[cast(sum(x for j,x in row)) for row in aa]
        bb=[cast(stored(x,q) if storage else x) for x in b]
        return ([[(j,cast(x)) for j,x in row] for row in aa],c,bb)

def solve_prepared(data,sys,T,N,q,anchor=False):
    aa,c,bb=data
    with mp.workprec(q):
        name,y0,f,exact=sys
        y=list(map(mp.mpf,y0));h=mp.mpf(T)/N
        for n in range(N):
            k=[]
            for i,row in enumerate(aa):
                Y=[z+h*sum(a*k[j][d] for j,a in row) for d,z in enumerate(y)]
                k.append(f((n+c[i])*h,Y))
            if anchor:
                y=[z+h*(k[0][d]+sum(w*(v[d]-k[0][d]) for w,v in zip(bb[1:],k[1:]))) for d,z in enumerate(y)]
            else:
                y=[z+h*sum(w*v[d] for w,v in zip(bb,k)) for d,z in enumerate(y)]
        assert all(mp.isfinite(x) for x in y)
        return y

def choices(rows,p,budget):
    B=lambda r:Q(r["b_l1"])
    E=lambda r:Q(r["principal_ratio"])/(budget//r["stages"])**p
    base=min(rows,key=lambda r:r["stages"])
    return [("base",base),("minimum-cancellation",min(rows,key=B)),
        ("minimum-truncation",min(rows,key=E)),
        ("minimum-cancellation-no-truncation-penalty",min((r for r in rows if E(r)<=E(base)),key=B)),
        ("minimum-truncation-no-cancellation-penalty",min((r for r in rows if B(r)<=B(base)),key=E))]

def main():
    d=json.loads(gzip.decompress(Path(__file__).with_name("midpoint-joint-frontier.json.gz").read_bytes()))
    out={}
    diff=lambda a,b:max(abs(x-y) for x,y in zip(a,b))
    for p in (12,16,20):
        rows=d[str(p)]["frontier"];budget=4*max(r["stages"] for r in rows)
        sel=choices(rows,p,budget);rr=[]
        with mp.workprec(1024):
            T=mp.mpf(1)/8
            systems=test_systems()+extra_systems()
            systems=[(n,[mp.mpf(1)/4],f,lambda t:[1/(1+3*mp.exp(-t))]) if n=="logistic" else (n,y,f,e) for n,y,f,e in systems]
            for label,r in sel:
                A,b=midpoint_extrapolation(p,r["j"]);N=budget//len(b)
                assert len(b)==r["stages"] and sum(map(abs,b))==Q(r["b_l1"])
                data={q:prepare(A,b,q,q<512) for q in (24,53,113,256,512,1024)}
                for sys in systems:
                    name=sys[0]
                    truth=sys[-1](T);ref=solve_prepared(data[1024],sys,T,N,1024)
                    r2=solve_prepared(data[512],sys,T,N,512)
                    trunc=diff(ref,truth)
                    assert diff(ref,r2)<=max(trunc,mp.mpf("1e-100"))*mp.mpf("1e-20"),(p,label,name,trunc,diff(ref,r2))
                    for q in (24,53,113,256):
                        y=solve_prepared(data[q],sys,T,N,q)
                        rr.append(dict(label=label,model=name,q=q,stages=len(b),steps=N,evals=N*len(b),
                          truncation=mp.nstr(trunc,20),combined=mp.nstr(diff(ref,y),20),total=mp.nstr(diff(truth,y),20)))
                print(p,label,len(b),N,float(Q(r["b_l1"])),flush=True)
        out[str(p)]={"choices":dict(sel),"rows":rr}
        dump_panel(Path(__file__).with_name("midpoint-joint-probe.json.gz"),out)
if __name__=="__main__":main()
