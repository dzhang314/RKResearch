"""Exact repeated-clock separation and residual-gain certificates."""
from verify import (Q, add, scale, parse, forms, endpoint, certify, phase_gain,
                    product, Path, json, hashlib, math, sys)
from verify_sdp import certify_pd, root_interval
p=Path(__file__).resolve().parent
source=Path(sys.argv[1]).read_bytes()
assert hashlib.sha256(source).hexdigest()=="9bcf4ed484441fb7b70f07719c7826706dfc45ab340d6f531717bfcdb9b0f836"
certs=json.loads((p/"dual_certificates.json").read_text())
seen=[]
for name,A,b,c,start in parse(source.decode()):
    if len(set(c))==len(c):
        continue
    labels=list(dict.fromkeys(c));n=len(A)
    # B=(I+A)^(-1) A P, where P is the clock incidence matrix.
    B=[]
    for i in range(n):
        row=[sum(A[i][j] for j in range(i+1) if c[j]==t) for t in labels]
        for j in range(i):
            row=add(row,B[j],-A[i][j])
        B.append(scale(row,1/(1+A[i][i])))
    pairs=[(j,i) for i in range(n) for j in range(i) if c[i]==c[j]]
    assert all(B[i]!=B[j] for j,i in pairs)
    for mode in ("reevaluated","deduced"):
        V,out=forms(A,b,start,mode,b==A[-1]); m=len(V)
        candidates=[(*endpoint(V,out,s),s) for s in product((-1,1),repeat=m)]
        best=max(z[0] for z in candidates)
        cert=next((s for L,row,s in candidates if L==best
                   and certify(V,out,s,L,row)=="PSD"),None)
        if cert is not None:
            rec={"name":name,"mode":mode,"sharp_scalar_gain":root_interval(best,best),
                 "endpoint":cert}
        else:
            assert name=="KVAERNO_7_4_5" and mode=="deduced"
            key=name+":"+mode;dual=certs[key]
            L,lam=Q(dual["L"]),list(map(Q,dual["lambda"]))
            certify_pd(V,out,L,lam)
            phases=["0","-85/202","1133/272","2371/900","-55/987","0"]
            g=phase_gain(V,out,phases)
            assert best<g<=L
            lo,hi=root_interval(g,L)
            assert Q(hi)-Q(lo)<=Q(2,10**8)
            rec={"name":name,"mode":mode,"gain":[lo,hi],
                 "scalar_upper":root_interval(best,best)[1],
                 "phase_witness":phases}
        rec["separated_pairs"]=[(j+1,i+1) for j,i in pairs]
        print(json.dumps(rec))
        seen.append(rec)
assert len(seen)==6 and sum("sharp_scalar_gain" in r for r in seen)==5
