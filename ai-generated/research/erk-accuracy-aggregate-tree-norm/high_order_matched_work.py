"""Matched evaluation budgets for the three high-order constructor families."""
from compare_high_order import *
from pareto_probe import cast

def solve(A,b,sys,T,N,q,storage=None):
    with mp.workprec(q):
        name,y0,f,exact=sys
        if storage:
            A=[[stored(x,storage) for x in row] for row in A]
            b=[stored(x,storage) for x in b]
        aa=[[(j,cast(x)) for j,x in enumerate(row) if x] for row in A]
        c=[cast(sum(row)) for row in A];bb=list(map(cast,b))
        y=list(map(mp.mpf,y0));h=mp.mpf(T)/N
        for n in range(N):
            K=[]
            for i,row in enumerate(aa):
                Y=[z+h*sum(a*K[j][d] for j,a in row) for d,z in enumerate(y)]
                if any(not mp.isfinite(v) or abs(v)>mp.mpf(10)**100 for v in Y):return None
                K.append(f((n+c[i])*h,Y))
            y=[z+h*sum(w*k[d] for w,k in zip(bb,K)) for d,z in enumerate(y)]
            if any(not mp.isfinite(v) or abs(v)>mp.mpf(10)**100 for v in y):return None
        return y

def main():
    import sys
    for p in map(int,sys.argv[1:] or [12,16,20]):
        methods=method_set(p);budget=4*len(methods[0][2]);results=[]
        with mp.workprec(1024):
            T=mp.mpf(1)/8
            for name,A,b in methods:
                N=budget//len(b)
                for sys in test_systems():
                    nm,y,f,exact=sys
                    if nm=="logistic":sys=(nm,[mp.mpf(1)/4],f,lambda t:[1/(1+3*mp.exp(-t))])
                    truth=sys[-1](T);ref=solve(A,b,sys,T,N,512)
                    # The guard means a stopped execution, not a theorem
                    # of divergence. Confirm the reference at higher precision.
                    ref2=solve(A,b,sys,T,N,1024)
                    assert (ref is None)==(ref2 is None)
                    if ref is not None:
                        assert max(abs(u-v) for u,v in zip(ref,ref2))<=max(
                            max(abs(u-v) for u,v in zip(ref2,truth)),mp.mpf("1e-100"))*mp.mpf("1e-20")
                    ref=ref2
                    diff=lambda u,v:None if u is None or v is None else mp.nstr(max(abs(a-b) for a,b in zip(u,v)),20)
                    for q in (24,53,113):
                        y=solve(A,b,sys,T,N,q,q)
                        results.append({"method":name,"model":nm,"q":q,"steps":N,"evals":N*len(b),
                                        "truncation":diff(ref,truth),"combined":diff(ref,y),"total":diff(y,truth),
                                        "intended_guard":ref is None,"native_guard":y is None})
                print(p,name,N,N*len(b),"of",budget,flush=True)
        dump_panel(Path(__file__).with_name(f"high-order-matched-{p}.json.gz"),results)
if __name__=="__main__":main()
