"""Exact minimum-L1 output repair through order two, no same-format claim."""
from algebraic_storage_p12 import *

def repair(A,b):
    c=[sum(row) for row in A];i=min(range(len(b)),key=c.__getitem__);j=max(range(len(b)),key=c.__getitem__)
    L,U=c[i],c[j]
    r0=1-sum(b);r1=Q(1,2)-sum(x*y for x,y in zip(c,b))
    l=(U*r0-r1)/(U-L);r=(r1-L*r0)/(U-L)
    assert l+r==r0 and L*l+U*r==r1
    z=b.copy();z[i]+=l;z[j]+=r
    assert sum(z)==1 and sum(x*y for x,y in zip(c,z))==Q(1,2)
    assert sum(abs(x-y) for x,y in zip(z,b))==max(abs(r0),abs((2*r1-(U+L)*r0)/(U-L)))
    return z,(i,j),abs(l)+abs(r)

def main():
    tables={}
    for file in FILES:
        for label,o in json.loads(file.read_text()).items():tables[label]=algebraic_table(o,1024)
    tables.update({"Euler":euler_extrapolation(12),"midpoint":midpoint_extrapolation(12),
                   "midpoint-low-B":midpoint_extrapolation(12,(1,2,3,4,6,17))})
    prior=json.loads(gzip.decompress((HERE/"algebraic-storage-p12.json.gz").read_bytes()))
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
                z,indices,cost=repair(a1,b1);res=residuals(a1,z)
                assert all(x==0 for v in res[:2] for x in v)
                scores[label+"/"+str(q)]={"indices":indices,"l1_cost":str(cost),"grade3_max":str(max(map(abs,res[2]))),"r0":str(1-sum(b1))}
                exact=prepare(a1,z,1024,False)
                for s in systems:
                    y=ref[s[0]];p=next(r for r in prior["rows"] if r["method"]==label and r["q"]==q and r["model"]==s[0])
                    result=solve_prepared(exact,s,T,N,1024)
                    rows.append(dict(p,repaired_storage=mp.nstr(diff(y,result),20)))
            print(label,flush=True)
            dump_panel(HERE/"two-moment-repair-p12.json.gz",dict(rows=rows,scores=scores))
if __name__=="__main__":main()
