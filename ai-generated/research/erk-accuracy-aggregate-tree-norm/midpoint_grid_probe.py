"""Validate and compare the exact grid frontier at fixed work."""
from midpoint_grid import *
from high_order_matched_work import solve
from pareto_probe import cast

def main():
    data=json.loads(gzip.decompress(Path(__file__).with_name("midpoint-grid-frontier.json.gz").read_bytes()))
    out={}
    for p in (12,16,20):
        hull=data[str(p)]["frontier"];budget=4*hull[-1]["stages"];rows=[]
        for label,record in (("minimum-width",hull[0]),("middle",hull[len(hull)//2]),("minimum-cancellation",hull[-1])):
            js=record["j"];A,b=midpoint_extrapolation(p,js);s=len(b)
            assert s==record["stages"] and sum(map(abs,b))==Q(record["b_l1"])
            P,_=fixed_output_constraints(A,p)
            assert P[:,:-1]*rational_vec(b)==P[:,-1]
            # Independent full Gram checks at order 12 for the two new grids.
            if p==12 and label!="minimum-width":
                old=json.loads(gzip.decompress(Path(__file__).with_name("high-order-12.json.gz").read_bytes()))["midpoint"]
                for scaled,key in ((False,"relative"),(True,"conventional")):
                    e,_=aggregate(A,b,p+1,scaled)
                    assert all(x==0 for x in e[:p])
                    assert e[p]==Q(old[key]["principal_squared"])*Q(record["principal_ratio"])**2
            N=budget//s
            with mp.workprec(1024):
                T=mp.mpf(1)/8
                for sys in test_systems():
                    nm,y,f,exact=sys
                    if nm=="logistic":sys=(nm,[mp.mpf(1)/4],f,lambda t:[1/(1+3*mp.exp(-t))])
                    truth=sys[-1](T);ref=solve(A,b,sys,T,N,1024);r2=solve(A,b,sys,T,N,512)
                    diff=lambda u,v:max(abs(a-b) for a,b in zip(u,v))
                    trunc=diff(ref,truth);assert diff(ref,r2)<=max(trunc,mp.mpf("1e-100"))*mp.mpf("1e-20")
                    for q in (24,53,113,256):
                        y=solve(A,b,sys,T,N,q,q)
                        assert y is not None
                        rows.append({"label":label,"model":nm,"q":q,"stages":s,"steps":N,"evals":s*N,
                            **{k:mp.nstr(v,20) for k,v in {"truncation":trunc,
                                "combined":diff(ref,y),"total":diff(truth,y)}.items()}})
            print(p,label,s,N,record["b_l1"],record["principal_ratio"],flush=True)
        out[str(p)]=rows
        dump_panel(Path(__file__).with_name("midpoint-grid-probe.json.gz"),out)
if __name__=="__main__":main()
