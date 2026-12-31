"""Small exact-flow one-step controls, not an application census."""
from optimize_output import *
from mpmath import mp

def test_systems():
    exp,sin,cos,sqrt=mp.exp,mp.sin,mp.cos,mp.sqrt
    return [
        ("decay",[1],lambda t,y:[-y[0]],lambda t:[exp(-t)]),
        ("oscillator",[1,0],lambda t,y:[y[1],-y[0]],lambda t:[cos(t),-sin(t)]),
        ("logistic",[mp.mpf(1)/3],lambda t,y:[y[0]*(1-y[0])],lambda t:[1/(1+2*exp(-t))]),
        ("quadratic-growth",[1],lambda t,y:[y[0]**2],lambda t:[1/(1-t)]),
        ("cubic-decay",[1],lambda t,y:[-y[0]**3],lambda t:[1/sqrt(1+2*t)]),
        ("time-varying-linear",[1],lambda t,y:[t*y[0]],lambda t:[exp(t*t/2)]),
        ("oscillatory-forcing",[0],lambda t,y:[sin(t)],lambda t:[1-cos(t)]),
        ("triangular-quadratic",[0,1],lambda t,y:[y[1]**2,-y[1]],lambda t:[(1-exp(-2*t))/2,exp(-t)]),
    ]
def mpq(x):
    x=Q(x);return mp.mpf(x.numerator)/x.denominator

def main():
    r=json.loads(Path(__file__).with_name("output-optimization.json").read_text())
    result={}
    with mp.workdps(90):
        for name,p,A,parents in panel():
            if name not in r or "conventional" not in r[name]:continue
            a=[[(j,mpq(x)) for j,x in enumerate(row) if x] for row in A]
            clock=[mpq(sum(row)) for row in A]
            outputs={f"parent-{i}":list(map(mpq,b)) for i,b in enumerate(parents)}
            for scale in ("relative","conventional"):
                for kind in ("optimal","blend"):
                    outputs[scale+"-"+kind]=list(map(mpq,r[name][scale][kind+"_b"]))
            rows=[]
            for model,y0,f,exact in test_systems():
                y0=list(map(mp.mpf,y0))
                for N in (4,16):
                    h=mp.mpf(1)/N;K=[]
                    for i,row in enumerate(a):
                        Y=[y+h*sum(x*K[j][d] for j,x in row) for d,y in enumerate(y0)]
                        K.append(f(h*clock[i],Y))
                    target=exact(h)
                    e={}
                    for label,b in outputs.items():
                        step=[y+h*sum(w*k[d] for w,k in zip(b,K)) for d,y in enumerate(y0)]
                        e[label]=mp.nstr(max(abs(x-y) for x,y in zip(step,target)),25)
                    rows.append({"model":model,"h":str(h),"errors":e})
            summary={}
            for kind in ("relative-optimal","conventional-optimal","relative-blend","conventional-blend"):
                win=ties=loss=0
                for row in rows:
                    e=row["errors"];best=min(mp.mpf(v) for k,v in e.items() if k.startswith("parent-"))
                    val=mp.mpf(e[kind])
                    # Numerical tie tolerance only for near-zero arithmetic/noise.
                    if abs(val-best)<=mp.mpf("1e-75"):ties+=1
                    elif val<best:win+=1
                    else:loss+=1
                summary[kind]=[win,ties,loss]
            result[name]={"comparisons":summary,"rows":rows}
            print(name,summary,flush=True)
    Path(__file__).with_name("output-probe.json").write_text(json.dumps(result,indent=2)+"\n")
if __name__=="__main__":main()
