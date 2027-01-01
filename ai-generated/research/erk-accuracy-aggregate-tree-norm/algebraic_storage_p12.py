"""Independent order-12 algebraic constructors, storage and anchor controls."""
from midpoint_joint_probe import *
from midpoint_storage_probe import residuals
from statistics import median

HERE=Path(__file__).resolve().parent
FILES=[HERE.parent/"erk-accuracy-feagin-exact-reconstruction/feagin12-exact-tables.json",
       HERE.parent/"erk-accuracy-hairer-ono-curtis-exact-reconstruction/exact-tables12.json"]

def algebraic_table(o,q):
    with mp.workprec(q):
        basis=[mp.mpf(1)]
        for coeffs in o["squares"]:
            u=mp.sqrt(sum(cast(Q(z))*b for z,b in zip(coeffs,basis)))
            basis+= [u*b for b in basis]
        if "cubicPolynomial" in o:
            p=o["cubicPolynomial"]
            a,b=map(lambda z:cast(Q(z)),o["cubicRootIsolation"])
            z=mp.findroot(lambda x:mp.polyval(p,x),(a,b))
            assert a<z<b
            u=p[0]*z;basis=basis+[u*x for x in basis]+[u*u*x for x in basis]
        def val(v):
            if all(Q(x)==0 for x in v):return Q(0)
            z=sum(cast(Q(x))*b for x,b in zip(v,basis))
            s,m,e,_=z._mpf_
            return (-1 if s else 1)*Q(m)*Q(2)**e
        A=[[val(x) for x in row] for row in o["A"]];b=[val(x) for x in o["b"]]
        assert abs(sum(b)-1)<Q(2)**(-q+60)
        return A,b

def main():
    tables={}
    for file in FILES:
        for label,o in json.loads(file.read_text()).items():
            a=algebraic_table(o,512);b=algebraic_table(o,1024)
            for q in [24,53,113]:
                assert [[stored(x,q) for x in row] for row in a[0]]==[[stored(x,q) for x in row] for row in b[0]]
                assert [stored(x,q) for x in a[1]]==[stored(x,q) for x in b[1]]
            tables[label]=b
    tables.update({"Euler":euler_extrapolation(12),"midpoint":midpoint_extrapolation(12),
                   "midpoint-low-B":midpoint_extrapolation(12,(1,2,3,4,6,17))})
    # No claim of a globally optimal choice; the last grid is a controlled alternative.
    rows=[];scores={}
    with mp.workprec(1024):
        T=mp.mpf(1)/8;W=268
        systems=test_systems()+extra_systems()
        systems=[(n,[mp.mpf(1)/4],f,lambda t:[1/(1+3*mp.exp(-t))]) if n=="logistic" else (n,y,f,e) for n,y,f,e in systems]
        diff=lambda a,b:max(abs(x-y) for x,y in zip(a,b))
        for label,(A,b) in tables.items():
            N=W//len(b);hi=prepare(A,b,1024,False);hi2=prepare(A,b,512,False)
            ref={s[0]:solve_prepared(hi,s,T,N,1024) for s in systems}
            for s in systems:
                assert diff(ref[s[0]],solve_prepared(hi2,s,T,N,512))<mp.mpf("1e-120")
            for q in (24,53,113):
                a1=[[stored(x,q) for x in row] for row in A];b1=[stored(x,q) for x in b]
                res=residuals(a1,b1);scores[label+"/"+str(q)]={"b_l1":str(sum(map(abs,b))),"residual1":str(res[0][0]),"residual2":str(res[1][0])}
                exact=prepare(a1,b1,1024,False);lo=prepare(a1,b1,q,False)
                for s in systems:
                    name=s[0];y=ref[name];truth=s[-1](T)
                    st=solve_prepared(exact,s,T,N,1024)
                    an=solve_prepared(exact,s,T,N,1024,True)
                    native=solve_prepared(lo,s,T,N,q)
                    anchored=solve_prepared(lo,s,T,N,q,True)
                    vals={"truncation":diff(y,truth),"storage":diff(y,st),"anchored_storage":diff(y,an),"arithmetic":diff(st,native),"anchored_arithmetic":diff(an,anchored),"total":diff(truth,native),"anchored_total":diff(truth,anchored)}
                    rows.append(dict(method=label,model=name,q=q,stages=len(b),steps=N,**{k:mp.nstr(v,20) for k,v in vals.items()}))
            print(label,len(b),N,flush=True)
            dump_panel(HERE/"algebraic-storage-p12.json.gz",{"rows":rows,"scores":scores})
if __name__=="__main__":main()
