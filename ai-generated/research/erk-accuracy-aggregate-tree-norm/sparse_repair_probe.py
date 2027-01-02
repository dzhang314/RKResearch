"""Exact grade-three repair: 15 primal-dual certificates, 225 trajectories."""
from two_moment_repair_probe import *
from sparse_output_repair import grade3_repair

def main():
    tables=p12_tables()
    old=p12_panel_index("two-moment-repair-p12.json.gz")
    rows=[];scores={}
    with mp.workprec(1024):
        T=mp.mpf(1)/8;W=WORK
        systems=p12_systems()
        for label,(A,b) in tables.items():
            N=W//len(b);hi=prepare(A,b,1024,False)
            ref={s[0]:solve_prepared(hi,s,T,N,1024) for s in systems}
            for q in PRECISIONS:
                a1,b1=rounded_table(A,b,q)
                z,d,y,it=grade3_repair(a1,b1);res=residuals(a1,z)
                assert all(x==0 for v in res[:3] for x in v)
                scores[label+"/"+str(q)]={"nonzero_correction":{str(i):str(x) for i,x in enumerate(d) if x},
                    "dual":list(map(str,y)),"iterations":it,"l1_cost":str(sum(map(abs,d))),
                    "grade4_max":str(max(map(abs,res[3])))}
                exact=prepare(a1,z,1024,False)
                for s in systems:
                    p=old[label,q,s[0]]
                    y0=ref[s[0]];result=solve_prepared(exact,s,T,N,1024)
                    rows.append(dict(p,grade3_storage=mp.nstr(diff(y0,result),20)))
            print(label,flush=True)
            dump_panel(HERE/"sparse-repair-p12.json.gz",dict(rows=rows,scores=scores))
if __name__=="__main__":main()
