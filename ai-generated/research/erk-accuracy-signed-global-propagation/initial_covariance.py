#!/usr/bin/env python3
"""Two-source archived endpoint arithmetic-context ablation; no trajectory evaluation."""
import argparse,collections,gzip,hashlib,json,math
from pathlib import Path
import numpy as np
import gmpy2 as G
import signed_global as B
Q=G.mpq
HD="erk-accuracy-high-dimensional-holdout/"
PACK="erk-accuracy-signed-global-propagation/"
FORMATS=(11,24,53)
def geometry(m):
    y=tuple(map(Q,m.get("x0",m.get("states",[[]])[0])));d=m["dimension"]
    assert len(y)==d
    x=y+(Q(0),);f=[];D=[]
    for row in m["monomials"]:
        f.append(sum(Q(c)*math.prod(x[j]for j in mon)for c,mon in row))
        g=[Q(0)]*d
        for c,mon in row:
            for k,j in enumerate(mon):
                if j<d:g[j]+=Q(c)*math.prod(x[v]for i,v in enumerate(mon)if i!=k)
        D.append(g)
    z=sum(a*a for a in y)/d
    g=sum(a*a for a in f)/d
    s=sum((a*y[k])**2 for row in D for k,a in enumerate(row))/d
    return y,(float(z),float(g),float(s))
def row(m,method,table,fmt,div,actual,source,geom):
    y,(state,slope,stage)=geom
    p=method["order"];F=method["format"][str(fmt)];h=float(Q(m["h"])/div);N=8*div;u=2.**(-fmt)
    A0=u*math.sqrt(N/6*state);A1=u*h*math.sqrt(N/6*((F["outEnergy"]+F["storeEnergy"])*slope+F["stageEnergy"]*stage))
    A=math.hypot(A0,A1)
    I=B.rms(np.asarray([float(a-b)for a,b in zip(B.qround(y,fmt),y)]))
    intrinsic=[N*h**(p+1)*method["relativeNorms"]["Linf"],N*u*h**F["leadingGrade"]*F["leadingMagnitude"],N*u*h*F["K0"]]
    D={"Acontext":A,"AinitNoStore":A1,"AinitStoreOnly":A0,"Iraw":I,
       "rawIntrinsic":math.hypot(*intrinsic),
       "rawIntrinsicRootN":math.hypot(intrinsic[0],intrinsic[1],intrinsic[2]/math.sqrt(N)),
       "rawReplaceA":math.hypot(intrinsic[0],intrinsic[1],A),
       "rawReplaceAWithInput":math.hypot(intrinsic[0],intrinsic[1],A,I),
       "observedRSS":math.hypot(*actual[:4]),
       "initialStoreVarianceFraction":A0*A0/(A*A)}
    return dict(model=m["id"],domain=m["broad_domain"],subtype=m["subtype"],family=method["family"],method=method["id"],
                order=p,format=fmt,div=div,source=source,actual=actual,intrinsic=intrinsic,pred=D,
                nonnegativeWeights=all(Q(b)>=0 for b in table["rounded"][str(fmt)][1]))
def load():
    models={m["id"]:m for m in B.read(B.MEM+"catalog.json")};high={m["id"]:m for m in B.read(HD+"catalog.json")}
    methods={r["id"]:r for r in B.read(B.MEM+"methods.json")};tables={r["id"]:r for r in B.read(B.MEM+"format-tables.json.gz")}
    assert tables["HeHuangQD4"]["intervals"]==tables["Classical RK4"]["intervals"]
    highscore=B.read(HD+"scores-frozen.json");pub={k for k,v in highscore.items()if v["group"]=="published"};assert len(pub)==18
    for k in pub:
        x=highscore[k];y=methods[k]
        assert x["order"]==y["order"]
        # Use conservative shared family grouping from the later catalogue.
        assert abs(x["relativeMax"]/y["relativeNorms"]["Linf"]-1)<1e-12
        for fmt,w in x["formats"].items():
            z=y["format"][fmt]
            assert w["grade"]==z["leadingGrade"] and abs(w["K0"]/z["K0"]-1)<1e-14
            for a,b in (("magnitude","leadingMagnitude"),("C_out2","outEnergy"),("C_stage2","stageEnergy"),("C_store2","storeEnergy")):
                assert float(Q(w[a]))==z[b]
    g={m["id"]:geometry(m)for m in list(models.values())+list(high.values())}
    rows=[]
    for block in B.read(B.MEM+"global-observations.json.gz"):
        mid=block["id"];m=models[mid];assert not block["failures"]
        for d in block["observations"]:
            k=d["method"]
            if k=="HeHuangQD4":continue
            for fmt in FORMATS:
                a=d["formats"][str(fmt)]
                E=[d["truncation"],a["coefficient"],a["input"],a["arithmetic"],a["total"]]
                rows.append(row(m,methods[k],tables[k],fmt,d["div"],E,"memory-electrodiffusion",g[mid]))
    z=B.read(HD+"global-observations.json.gz")
    assert z["columns"]==["case","method","divisor","bits","horizon","steps","trunc","coeff","initial","arith","total","floor"]
    for mid,k,div,fmt,H,N,T,C,I,A,V,floor in z["rows"]:
        if H!=8 or fmt not in FORMATS:continue
        assert N==8*div and not floor and k in pub
        rows.append(row(high[mid],methods[k],tables[k],fmt,div,[T,C,I,A,V],"high-dimensional",g[mid]))
    assert len(rows)==2070 and len({(r["model"],r["method"],r["div"],r["format"])for r in rows})==len(rows)
    return sorted(rows,key=lambda r:(r["model"],r["method"],r["div"],r["format"])),{k:v[1]for k,v in g.items()}
def cellkeys(r):
    return (r["domain"],r["subtype"],r["model"],r["model"],r["order"],(r["family"],r["family"]),r["source"],r["method"])
def fit(C,mask):
    pool,order,gamma,fallback=C.fit(mask)
    X=C.intrinsic
    p=X*np.exp2(pool);o=X*np.exp2(order)
    ar=C.data["Acontext"];arCal=ar*2**gamma;I=C.data["Iraw"]
    det=o[:,0]**2+o[:,1]**2
    return np.column_stack([np.linalg.norm(p,axis=1),np.linalg.norm(o,axis=1),
      np.sqrt(det+ar**2),np.sqrt(det+arCal**2),np.sqrt(det+arCal**2+I**2)]),fallback,gamma
CH={
 "arithmetic":(3,("intrinsicA","AinitNoStore","AinitStoreOnly","Acontext")),
 "total":(4,("rawIntrinsic","rawIntrinsicRootN","rawReplaceA","rawReplaceAWithInput","observedRSS"))}
FIT=("pooledIntrinsic","orderIntrinsic","calibrateTCReplaceA","calibrateTCReplaceACal","calibrateTCReplaceACalInput")
def analyze(rows):
    # Use precisely the previous hierarchical leaf weighting, adding the
    # second source at the same leaf as the earlier joint analysis.
    B.cellkeys=cellkeys
    C=B.Cells(rows);P=B.Pairs(C)
    src=np.array([r["source"]for r in rows]);P.source=src[P.I]
    nn=np.array([r["nonnegativeWeights"]for r in rows])
    sets={"all":P.all,"bothNonnegativeWeights":nn[P.I]&nn[P.J]}
    for s in sorted(set(P.source)):sets["source:"+s]=P.source==s
    for q in FORMATS:sets["q"+str(q)]=P.format==q
    for p in sorted(set(P.order)):sets["p"+str(p)]=P.order==p
    d=np.argmax(C.actual[:,:4],axis=1)
    sets["bothArithmeticDominant"]=(d[P.I]==3)&(d[P.J]==3)
    sets["notBothArithmeticDominant"]=~sets["bothArithmeticDominant"]
    out={}
    for ch,(j,names)in CH.items():
        vals=np.column_stack([C.data[n]for n in names]);target=C.actual[:,j]
        o={"fixed":{k:B.finish(P.metric(target,vals,m),names)for k,m in sets.items()if np.any(m)}}
        for mode,cellGroup in (("domain",C.domain),("source",src)):
            z=getattr(P,mode);cold={k:[]for k in sets};falls=0;scales=[];n0=0
            for s in sorted(set(z)):
                held=z==s
                for f in sorted(set(P.f1[held])|set(P.f2[held])):
                    test=held&P.fam(f)
                    train=(cellGroup!=s)&(C.family!=f)
                    vv=vals
                    if ch=="total":
                        cal,fall,gamma=fit(C,train);vv=np.column_stack([vals,cal])
                        falls+=fall;scales.append(gamma);n0+=1
                    for k,m in sets.items():
                        mask=m&test
                        if np.any(mask):cold[k].append((s,f,P.metric(target,vv,mask)))
            nnames=names+(FIT if ch=="total"else ())
            o["held:"+mode]={k:B.folds_summary(v,nnames)for k,v in cold.items()if v}
            if ch=="total":o["calibration:"+mode]={"fits":n0,"orderFallbacks":falls,"contextArithmeticLog2Scale":B.summarize(scales)}
        out[ch]=o
    ar=C.actual[:,3]
    out["absoluteArithmetic"]={}
    out["coverage"]={"rows":len(rows),"models":len(set(C.model)),"pairs":len(P.I),
      "formats":list(FORMATS),"families":len(set(C.family)),"sourceRows":dict(collections.Counter(src))}
    for s in sorted(set(src)):
        o={}
        for q in FORMATS:
            i,w=C.W.get((src==s)&(C.format==q))
            z={k:C.data[k][i]/ar[i]for k in CH["arithmetic"][1]}
            r=C.data["Iraw"][i];I=C.actual[i,2];g=(r>0)&(I>0)
            o[str(q)]={"count":len(i),"predictedArithmeticOverObserved":{k:B.weighted_ratios(v,w)for k,v in z.items()},
               "weightedMeanAbsLog2":{k:float(w@np.abs(np.log2(v)))for k,v in z.items()},
               "storeVarianceFraction":B.weighted_ratios(C.data["initialStoreVarianceFraction"][i],w),
               "inputNonzeroBoth":int(g.sum()),"inputRatio":B.weighted_ratios(r[g]/I[g],w[g]/w[g].sum())if np.any(g)else None}
        out["absoluteArithmetic"][s]=o
    return out
def main():
    a=argparse.ArgumentParser();a.add_argument("--repo",type=Path,required=True);a.add_argument("--expected",type=Path);a.add_argument("--out",type=Path);a.add_argument("--verbose",action="store_true");arg=a.parse_args()
    B.configure(arg.repo)
    # Pin the unchanged helper implementation as well as all observed inputs.
    B.source(PACK+"signed_global.py")
    rows,geom=load();stats=analyze(rows)
    result={"inputSHA256":B.PIN,"initialGeometry":geom,"rowsSHA256":hashlib.sha256(B.canonical(rows)).hexdigest(),
       "analysis":stats,"scope":"Frozen initial covariance ablation on two prior 8H endpoint archives. No trajectory rerun or new ODEs. Not a second signed-path panel."}
    raw=B.canonical(result);sha=hashlib.sha256(raw).hexdigest();gz=gzip.compress(raw,mtime=0)
    expected={"inputSHA256":B.PIN,"rawSHA256":sha,"rawBytes":len(raw),"gzipBytes":len(gz),"rowsSHA256":result["rowsSHA256"]}
    if arg.expected:assert json.loads(arg.expected.read_bytes())==expected;print("EXPECTED PASS")
    if arg.out:arg.out.write_bytes(gz if arg.out.suffix==".gz"else raw)
    print("RECEIPT "+json.dumps(expected,sort_keys=True,separators=(",",":")))
    if arg.verbose:print("RESULT "+raw.decode().strip())
    else:
        sm={ch:{key:{s:v for s,v in o.items()if s=="all"or s.startswith("source:")or s.startswith("q")or s in ("bothNonnegativeWeights","bothArithmeticDominant")}for key,o in stats[ch].items()if key in ("fixed","held:domain","held:source")}for ch in CH}
        print("SUMMARY "+json.dumps({"coverage":stats["coverage"],"absoluteArithmetic":stats["absoluteArithmetic"],"scores":sm},sort_keys=True,separators=(",",":"),default=str))
    return result
if __name__=="__main__":main()
