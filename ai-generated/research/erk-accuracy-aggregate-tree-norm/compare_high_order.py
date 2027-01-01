"""Exact high-order norms and controlled finite-precision one-step tests."""
from extrapolation import *
from pareto_probe import step,stored,mp
from output_probe import test_systems
from optimize_output import fixed_output_constraints,rational_vec
from statistics import median
import gzip

def dump_panel(path,data):
    path.write_bytes(gzip.compress((json.dumps(data,indent=2)+"\n").encode(),mtime=0))

def midpoint_extrapolation(p,js=None):
    assert p>=2 and p%2==0
    # Even modified-midpoint paths, endpoint smoothing, then
    # polynomial extrapolation in squared reciprocal substep count.
    A=[[]];b=[Q(0)]
    js=tuple(range(1,p//2+1)) if js is None else tuple(js)
    assert len(js)==p//2 and all(j>0 for j in js) and len(set(js))==len(js)
    ks=[2*j for j in js]
    for k in ks:
        x=Q(1,k*k)
        w=Q(prod(-Q(1,j*j)/(x-Q(1,j*j)) for j in ks if j!=k))
        start=len(b)
        prev=[Q(0)]*start
        cur=prev.copy();cur[0]=Q(1,k)
        for i in range(1,k+1):
            A.append(cur.copy());b.append(Q(0))
            prev.append(Q(0));cur.append(Q(0))
            if i==k:
                # y_k and y_{k-1} are already linear combinations
                # of previous derivatives, plus one final evaluation.
                for j,(u,v) in enumerate(zip(prev,cur)):
                    b[j]+=w*(u+v)/2
                b[-1]+=w/(2*k)
            else:
                nxt=prev.copy();nxt[start+i-1]+=Q(2,k)
                prev,cur=cur,nxt
    return A,b

def signed_reverse(p):
    root=Path(__file__).resolve().parent.parent/"erk-signed-reverse"
    path={12:"order-12-factorial-25/tableau-12-factorial-25.json",
          16:"tableau-16-weighted.json",
          20:"order-20-factorial-70/tableau-20-factorial-70.json"}[p]
    d=json.loads((root/path).read_text())
    return [[Q(x) for x in row] for row in d["A"]],[Q(x) for x in d["b"]]

def method_set(p):
    return [("euler",*euler_extrapolation(p)),
            ("midpoint",*midpoint_extrapolation(p)),
            ("signed-reverse",*signed_reverse(p))]

def precision_probes(p,name,A,b):
    ref_precision=({12:512,16:2048,20:8192}[p] if name=="signed-reverse" else 512)
    rows=[]
    with mp.workprec(2*ref_precision):
        for sys in test_systems():
            name_sys,y0,f,exact=sys
            if name_sys=="logistic":sys=(name_sys,[mp.mpf(1)/4],f,lambda t:[1/(1+3*mp.exp(-t))])
            for h in (mp.mpf(1)/8,mp.mpf(1)/32):
                diff=lambda u,v:max(abs(a-b) for a,b in zip(u,v))
                y=step(A,b,sys,h,ref_precision)
                truth=sys[-1](h)
                y2=step(A,b,sys,h,2*ref_precision)
                trunc=diff(y2,truth)
                refgap=diff(y,y2)
                assert refgap<=max(trunc,mp.mpf("1e-100"))*mp.mpf("1e-20"),(p,name,name_sys,h,refgap,trunc)
                for q in (24,53,113):
                    aq=[[stored(x,q) for x in row] for row in A];bq=[stored(x,q) for x in b]
                    stored_path=step(aq,bq,sys,h,2*ref_precision)
                    native=step(aq,bq,sys,h,q)
                    rows.append({"model":name_sys,"h":str(h),"precision":q,
                                 **{k:mp.nstr(v,20) for k,v in {"truncation":trunc,
                                   "storage":diff(y2,stored_path),"arithmetic":diff(stored_path,native),
                                   "combined":diff(y2,native),"total":diff(truth,native),
                                   "reference_gap":refgap}.items()}})
    return {"reference_bits":2*ref_precision,"probes":rows}

def replay_probes(p):
    path=Path(__file__).with_name(f"high-order-{p}.json.gz")
    out=json.loads(gzip.decompress(path.read_bytes()))
    for name,A,b in method_set(p):
        if name in out:
            out[name].update(precision_probes(p,name,A,b))
            print("reference checked",p,name,flush=True)
    dump_panel(path,out)

def run(p):
    out={}
    for name,A,b in method_set(p):
        # The extreme signed-reverse order-20 construction is included
        # in the guarded matched-work control, not the exact-norm panel.
        if p==20 and name=="signed-reverse":continue
        start=perf_counter()
        P,_=fixed_output_constraints(A,p)
        assert P[:,:-1]*rational_vec(b)==P[:,-1]
        r={"stages":len(b),"constraint_rank":P.rows,"b_l1":str(sum(map(abs,b))),
           "A_row_l1":str(max(sum(map(abs,row)) for row in A))}
        print(p,name,len(b),P.rows,"verified order",perf_counter()-start,flush=True)
        if name=="euler":
            old=json.loads(Path(__file__).with_name(f"extrapolation-{p}.json").read_text())
            for key in ("relative","conventional"):r[key]=old[key]
        else:
            for scaled in (False,True):
                t=perf_counter();e,n=aggregate(A,b,p+1,scaled)
                assert all(x==0 for x in e[:p]) and e[p]>0
                r["conventional" if scaled else "relative"]={"enumerated_small_trees":n,"principal_squared":str(e[p])}
                print(p,name,scaled,"seconds",perf_counter()-t,flush=True)
        r.update(precision_probes(p,name,A,b))
        out[name]=r
        dump_panel(Path(__file__).with_name(f"high-order-{p}.json.gz"),out)
    return out

if __name__=="__main__":
    import sys
    args=sys.argv[1:];replay="--probes" in args
    for p in map(int,[a for a in args if a!="--probes"] or [12,16,20]):
        (replay_probes if replay else run)(p)
