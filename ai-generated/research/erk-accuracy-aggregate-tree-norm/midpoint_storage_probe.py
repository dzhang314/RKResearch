"""Separate coefficient storage from arithmetic roundoff on the joint grids."""
from midpoint_joint_probe import *
from functools import cache

def residuals(A,b):
    rows=[[(j,a) for j,a in enumerate(row) if a] for row in A]
    @cache
    def v(t):
        z=[Q(1)]*len(b);n=1
        for u in t:
            w,d=v(u);n+=d
            for i,row in enumerate(rows):z[i]*=d*sum(a*w[j] for j,a in row)
        return tuple(z),n
    out=[]
    for n in range(1,5):
        out.append([n*sum(a*w for a,w in zip(b,v(t)[0]))-1 for t in direct_shapes(n)])
    return out

def main():
    path=Path(__file__).with_name("midpoint-joint-probe.json.gz")
    old=json.loads(gzip.decompress(path.read_bytes()));out={}
    diff=lambda a,b:max(abs(x-y) for x,y in zip(a,b))
    for p in (12,16,20):
        source=old[str(p)];rr=[];scores={}
        with mp.workprec(1024):
            T=mp.mpf(1)/8
            systems=test_systems()+extra_systems()
            systems=[(n,[mp.mpf(1)/4],f,lambda t:[1/(1+3*mp.exp(-t))]) if n=="logistic" else (n,y,f,e) for n,y,f,e in systems]
            for label,r in source["choices"].items():
                A,b=midpoint_extrapolation(p,r["j"]);N=next(x["steps"] for x in source["rows"] if x["label"]==label)
                intended=prepare(A,b,1024,False)
                exact={sys[0]:solve_prepared(intended,sys,T,N,1024) for sys in systems}
                assert all(all(z==0 for z in q) for q in residuals(A,b))
                for q in (24,53,113,256):
                    a1=[[stored(x,q) if x else Q(0) for x in row] for row in A]
                    b1=[stored(x,q) for x in b]
                    res=residuals(a1,b1);h=Q(1,8*N)
                    scores[f"{label}/{q}"]={
                       "b_l1":str(sum(map(abs,b))),"b_l2_squared":str(sum(x*x for x in b)),
                       "storage_l1":str(sum(abs(x-y) for x,y in zip(b,b1))),
                       "residual_max":[str(max(map(abs,z))) for z in res],
                       "signed_residuals":[list(map(str,z)) for z in res],
                       "weighted_linf":str(max(max(map(abs,z))*h**k for k,z in enumerate(res)))}
                    hi=prepare(a1,b1,1024,False)
                    hi2=prepare(a1,b1,512,False)
                    lo=prepare(A,b,q,True)
                    for sys in systems:
                        name=sys[0]
                        Y=solve_prepared(hi,sys,T,N,1024)
                        Y2=solve_prepared(hi2,sys,T,N,512)
                        Z=solve_prepared(lo,sys,T,N,q)
                        ref=exact[name]
                        ar=diff(Y,Z);st=diff(Y,ref)
                        assert diff(Y,Y2)<max(ar,st,mp.mpf("1e-100"))*mp.mpf("1e-20")
                        orig=next(x for x in source["rows"] if x["label"]==label and x["model"]==name and x["q"]==q)
                        assert mp.nstr(diff(ref,Z),20)==orig["combined"]
                        rr.append(dict(label=label,model=name,q=q,storage=mp.nstr(st,20),
                            arithmetic=mp.nstr(ar,20),combined=orig["combined"]))
                print(p,label,flush=True)
        out[str(p)]={"scores":scores,"rows":rr}
        dump_panel(Path(__file__).with_name("midpoint-storage-probe.json.gz"),out)
if __name__=="__main__":main()
