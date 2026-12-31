"""Selected points of the exact certified frontier; matched step diagnostics."""
from pareto_output import *
from output_probe import test_systems
from mpmath.libmp import from_rational,round_nearest
from mpmath import mp

def budget_output(data,B):
    B=S.Rational(B)
    for c in data["regions"]:
        lo=S.Rational(c["lo"]);hi=None if c["hi"] is None else S.Rational(c["hi"])
        a=S.Matrix(list(map(S.Rational,c["intercept"])))
        d=S.Matrix(list(map(S.Rational,c["slope"])))
        sg=S.Matrix(c["sign"])
        u=(sg.T*a)[0];v=(sg.T*d)[0]
        if B>=u+lo*v:
            lam=lo
        elif v<0:
            lam=(B-u)/v
            if lam<lo or (hi is not None and lam>hi):continue
        else:continue
        b=a+lam*d
        assert sum(map(abs,b))<=B
        # Iterate intervals in lambda order: first feasible penalty
        # is the constrained optimum, with equality unless lambda=0.
        assert lam==0 or sum(map(abs,b))==B
        return b,lam
    raise AssertionError(B)

def cast(x):
    x=Q(x)
    return mp.make_mpf(from_rational(x.numerator,x.denominator,mp.prec,round_nearest))
def stored(x,q):
    with mp.workprec(q):
        sign,m,e,_=cast(x)._mpf_
        return (-1 if sign else 1)*Q(m)*Q(2)**e

def step(A,b,system,h,precision):
    with mp.workprec(precision):
        name,y0,f,exact=system
        y=list(map(mp.mpf,y0));h=mp.mpf(h)
        aa=[[(j,cast(x)) for j,x in enumerate(row) if x] for row in A]
        c=[cast(sum(row)) for row in A];bb=list(map(cast,b));K=[]
        for i,row in enumerate(aa):
            Y=[z+h*sum(x*K[j][d] for j,x in row) for d,z in enumerate(y)]
            K.append(f(h*c[i],Y))
        return [z+h*sum(w*k[d] for w,k in zip(bb,K)) for d,z in enumerate(y)]

def main():
    d=json.loads(Path(__file__).with_name("pareto-output.json").read_text())
    results={}
    for key,scaled in (("relative",False),("conventional",True)):
        A,b0,N,G,best=problem(scaled)
        out={}
        for B in (1,2,4,8,16,32,64,128):
            b,lam=budget_output(d[key],B);w=b.col_join(S.Matrix([-1]))
            ratio=(w.T*G*w)[0]
            out[str(B)]={"lambda":str(lam),"b_l1":str(sum(map(abs,b))),
                         "squared_ratio":str(ratio),"b":[str(x) for x in b]}
            print(key,B,float(sum(map(abs,b))),float(ratio),flush=True)
        # Hold the exact 13-stage matrix, initial data, and operation order
        # fixed. Reference is high-precision execution of the same tableau.
        rows=[]
        with mp.workprec(256):
            for B in (1,2,4,128):
                b=list(map(Q,out[str(B)]["b"]))
                for sys in test_systems():
                    name,y0,f,exact=sys;h=mp.mpf(1)/16
                    if name=="logistic":
                        sys=(name,[mp.mpf(1)/4],f,lambda t:[1/(1+3*mp.exp(-t))])
                        exact=sys[-1]
                    reference=step(A,b,sys,h,256)
                    for q in (11,24,53):
                        aq=[[stored(x,q) for x in row] for row in A]
                        bq=[stored(x,q) for x in b]
                        stored_path=step(aq,bq,sys,h,256)
                        native=step(aq,bq,sys,h,q)
                        diff=lambda a,b:max(abs(x-y) for x,y in zip(a,b))
                        rows.append({"budget":B,"model":name,"q":q,
                          **{k:mp.nstr(v,20) for k,v in {
                          "combined":diff(reference,native),
                          "coefficient":diff(reference,stored_path),
                          "arithmetic":diff(stored_path,native),
                          "truncation":diff(reference,exact(h))}.items()}})
        results[key]={"budgets":out,"precision_probe":rows}
    Path(__file__).with_name("pareto-probe.json").write_text(json.dumps(results,indent=2)+"\n")
if __name__=="__main__":main()
