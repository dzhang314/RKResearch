"""First-stage anchor control for the high-order midpoint frontier."""
from midpoint_storage_probe import *

def main():
    path=Path(__file__).with_name("midpoint-joint-probe.json.gz")
    old=json.loads(gzip.decompress(path.read_bytes()))
    prior=json.loads(gzip.decompress(path.with_name("midpoint-storage-probe.json.gz").read_bytes()))
    out={}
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
                    res=residuals(a1,b1)
                    b2=b1.copy();b2[0]=1-sum(b2[1:])
                    corrected=residuals(a1,b2)
                    assert corrected[0]==[0] and corrected[1:]==res[1:]
                    h=Q(1,8*N)
                    scores[f"{label}/{q}"]={
                       "grade2":str(max(map(abs,corrected[1]))),
                       "weighted_linf":str(max(max(map(abs,z))*h**k for k,z in enumerate(corrected))),
                       "b_l1":str(sum(map(abs,b)))}
                    hi=prepare(a1,b2,1024,False)
                    hi2=prepare(a1,b2,512,False)
                    lo=prepare(A,b,q,True)
                    hi_anchor=prepare(a1,b1,1024,False)
                    for sys in systems:
                        name=sys[0]
                        Y=solve_prepared(hi,sys,T,N,1024)
                        Y2=solve_prepared(hi2,sys,T,N,512)
                        check=solve_prepared(hi_anchor,sys,T,N,1024,anchor=True)
                        Z=solve_prepared(lo,sys,T,N,q,anchor=True)
                        ref=exact[name]
                        ar=diff(Y,Z);st=diff(Y,ref)
                        lim=max(ar,st,mp.mpf("1e-100"))*mp.mpf("1e-20")
                        assert diff(Y,Y2)<lim and diff(Y,check)<lim
                        orig=next(x for x in source["rows"] if x["label"]==label and x["model"]==name and x["q"]==q)
                        prev=next(x for x in prior[str(p)]["rows"] if x["label"]==label and x["model"]==name and x["q"]==q)
                        rr.append(dict(label=label,model=name,q=q,storage=mp.nstr(st,20),
                            arithmetic=mp.nstr(ar,20),combined=mp.nstr(diff(ref,Z),20),total=mp.nstr(diff(sys[-1](T),Z),20),
                            direct_storage=prev["storage"],direct_arithmetic=prev["arithmetic"],direct_combined=prev["combined"],direct_total=orig["total"]))
                print(p,label,flush=True)
        out[str(p)]={"scores":scores,"rows":rr}
        # Save partial full-order checkpoints as well.
        dump_panel(Path(__file__).with_name("midpoint-anchor-probe.json.gz"),out)
if __name__=="__main__":main()
