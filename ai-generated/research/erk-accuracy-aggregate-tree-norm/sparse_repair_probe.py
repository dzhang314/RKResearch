"""Exact grade-three repair: 15 primal-dual certificates, 225 trajectories."""
from two_moment_repair_probe import *
from sparse_output_repair import grade3_repair

def main():
    tables={}
    for file in FILES:
        for label,o in json.loads(file.read_text()).items():tables[label]=algebraic_table(o,1024)
    tables.update({"Euler":euler_extrapolation(12),"midpoint":midpoint_extrapolation(12),
                   "midpoint-low-B":midpoint_extrapolation(12,(1,2,3,4,6,17))})
    old=json.loads(gzip.decompress((HERE/"two-moment-repair-p12.json.gz").read_bytes()))
    rows=[];scores={}
    with mp.workprec(1024):
        T=mp.mpf(1)/8;W=268
        systems=test_systems()+extra_systems()
        systems=[(n,[mp.mpf(1)/4],f,lambda t:[1/(1+3*mp.exp(-t))]) if n=="logistic" else (n,y,f,e) for n,y,f,e in systems]
        diff=lambda a,b:max(abs(x-y) for x,y in zip(a,b))
        for label,(A,b) in tables.items():
            N=W//len(b);hi=prepare(A,b,1024,False)
            ref={s[0]:solve_prepared(hi,s,T,N,1024) for s in systems}
            for q in (24,53,113):
                a1=[[stored(x,q) for x in row] for row in A];b1=[stored(x,q) for x in b]
                z,d,y,it=grade3_repair(a1,b1);res=residuals(a1,z)
                assert all(x==0 for v in res[:3] for x in v)
                scores[label+"/"+str(q)]={"nonzero_correction":{str(i):str(x) for i,x in enumerate(d) if x},
                    "dual":list(map(str,y)),"iterations":it,"l1_cost":str(sum(map(abs,d))),
                    "grade4_max":str(max(map(abs,res[3])))}
                exact=prepare(a1,z,1024,False)
                for s in systems:
                    p=next(r for r in old["rows"] if r["method"]==label and r["q"]==q and r["model"]==s[0])
                    y0=ref[s[0]];result=solve_prepared(exact,s,T,N,1024)
                    rows.append(dict(p,grade3_storage=mp.nstr(diff(y0,result),20)))
            print(label,flush=True)
            dump_panel(HERE/"sparse-repair-p12.json.gz",dict(rows=rows,scores=scores))
if __name__=="__main__":main()
