#!/usr/bin/env python3
"""Archived local coefficient-channel comparison for grouped mantissa profiles."""
import argparse,collections,gzip,hashlib,itertools,json,math
from pathlib import Path
import numpy as np
import grouped_mantissa as B
from fractions import Fraction as Q
PACK="erk-accuracy-grouped-mantissa-conditioning/"
MEM=B.MEM
NAMES=("leadActual","leadR1","leadR2","leadB1","leadB2","leadActive1","leadActive2","leadGroup1","leadGroup2","leadPhase",
       "max3Actual","max3R1","max3R2","max3Active1","max3Active2","max3Group1","max3Group2","max3Phase")
COND=("leadR1","leadR2","leadActive1","leadActive2","leadGroup1","leadGroup2")
def load_profiles():
    C= B.read(B.TC+"cq-scores.json.gz");T,pin=B.catalog(B.R);B.PIN.update(pin)
    met={r["id"]:r for r in B.read(MEM+"methods.json")};tab={r["id"]:r for r in B.read(MEM+"format-tables.json.gz")}
    db={}
    for name in sorted(met):
        n=B.S.normalize_name(name)
        if n in B.S.EXACT_ALIAS:continue
        db[n]=B.model(n,T[n],met[name],tab[name],C[n],3)
    assert len(db)==51
    return db
def scores(z,q,h):
    first=z["firstGrade"][str(q)]
    r=z["grades"][first-1];f=r["formats"][str(q)]
    # Same h^k/k! scale for every leading candidate. The common u cancels.
    def scale(v,n):
        c=Q(h)**n/math.factorial(n);return [str(Q(a)*c)for a in v]
    def field(r,k):
        if k=="actual":a=r["formats"][str(q)]["exactActual"];return [a,a]
        if k in r:return r[k]
        return r["formats"][str(q)][k]
    names=("actual","R1","R2","B1","B2","active1","active2","group1","group2","phase")
    out={("lead"+k[0].upper()+k[1:]):scale(field(r,k),first)for k in names}
    for k in ("actual","R1","R2","active1","active2","group1","group2","phase"):
        out["max3"+k[0].upper()+k[1:]]=B.maximum([scale(field(r,k),r["grade"])for r in z["grades"]])
    assert set(out)==set(NAMES)
    return out
class Weights:
    def __init__(self,key):
        D={};self.leaf=np.array([D.setdefault(k,len(D))for k in key]);self.N=len(D)
        self.T=B.S.Index(list(D))
    def get(self,mask):
        i=np.flatnonzero(mask)
        if not len(i):return i,np.empty(0)
        k=self.leaf[i];n=np.bincount(k,minlength=self.N)
        j,w=self.T.weights(n>0);u=np.zeros(self.N);u[j]=w
        a=u[k]/n[k];assert abs(a.sum()-1)<1e-10
        return i,a
def build(db):
    S=B.S;meta,panel,coverage=S.detailed();B.PIN.update(S.PIN)
    steps={}
    for r,n in (("erk-accuracy-geometric-continuum-holdout/","models.json"),("erk-accuracy-high-dimensional-holdout/","catalog.json"),(MEM,"catalog.json")):
        for m in B.read(r+n):
            steps[m["id"]]=tuple(map(Q,m["steps"]))if "steps"in m else Q(m["h"])
    keys=[];X=[];Y=[];sign=[];tgt=[];ok=[];Q0=[];G0=[];unknown=[]
    cache={}
    for key,data in sorted(panel.items()):
        mid,i,j,q=key;h=steps[mid];h=h[int(j)]if isinstance(h,tuple)else h/int(j)
        orders=collections.defaultdict(list)
        for n in sorted(data):
            if n not in db:continue
            k=db[n]["firstGrade"][str(q)];p=db[n]["order"]
            assert p==S.MS[n]["order"] and k==S.MS[n]["formats"][q]["grade"]
            orders[p,k].append(n)
        for (p,k),ns in orders.items():
            for a,b in itertools.combinations(ns,2):
                x,y=S.MS[a],S.MS[b]
                if x["family"]==y["family"]:continue
                e0,e1=data[a]["coefficient"],data[b]["coefficient"]
                if not S.good(e0)or not S.good(e1):continue
                if (a,q,h)not in cache:cache[a,q,h]=scores(db[a],q,h)
                if (b,q,h)not in cache:cache[b,q,h]=scores(db[b],q,h)
                v,w=cache[a,q,h],cache[b,q,h]
                valid=e0>0 and e1>0 and all(Q(v[n][0])>0 and Q(w[n][0])>0 for n in NAMES)
                rr=[B.ivsign(v[n],w[n])for n in NAMES]
                signs,un=zip(*rr);z=[B.logratio(v[n],w[n])for n in NAMES]if valid else [0.]*len(NAMES)
                keys.append(S.weight_keys(meta[mid],x,y,p));X.append(z);Y.append(math.log2(e0)-math.log2(e1)if valid else 0.)
                sign.append(signs);tgt.append((e0>e1)-(e0<e1));ok.append(valid);Q0.append(q);G0.append(k);unknown.append(un)
    A=np.asarray(X);Y=np.asarray(Y);sign=np.asarray(sign);tgt=np.asarray(tgt);ok=np.asarray(ok,bool)
    q=np.array(Q0);grade=np.array(G0);unknown=np.asarray(unknown,bool)
    W=Weights(keys)
    return dict(keys=keys,X=A,Y=Y,sign=sign,tgt=tgt,ok=ok,q=q,grade=grade,unknown=unknown,W=W,coverage=coverage)
def metric(P,mask,X=None,sign=None):
    if X is None:X=P["X"]
    if sign is None:sign=P["sign"]
    W=P["W"];Y=P["Y"];i,w=W.get(mask&P["ok"]);den=None;SSE=None
    if len(i):
        den=float(w@(Y[i]**2));SSE=w@((Y[i,None]-X[i])**2)
    j,v=W.get(mask&(P["tgt"]!=0))
    rank=v@((1+P["tgt"][j,None]*sign[j])/2)if len(j)else None
    return dict(pairs=int(mask.sum()),logPairs=len(i),rankPairs=len(j),den=den,sse=SSE,rank=rank)
def output(v,names):
    return {**{k:a for k,a in v.items()if k not in ("sse","rank")},
        "scores":{n:[1-float(v["sse"][i])/v["den"]if v["den"]and v["sse"]is not None else None,
                     float(v["rank"][i])if v["rank"]is not None else None]for i,n in enumerate(names)}}
def fold_summary(fs,names):
    if not fs:return None
    by=collections.defaultdict(list)
    for H,f,v in fs:by[H].append(v)
    l=[[v for v in rs if v["den"]]for rs in by.values()];l=[v for v in l if v]
    r=[[v for v in rs if v["rank"]is not None]for rs in by.values()];r=[v for v in r if v]
    den=float(np.mean([np.mean([v["den"]for v in z])for z in l]))if l else None
    sse=np.mean([np.mean([v["sse"]for v in z],axis=0)for z in l],axis=0)if l else None
    rank=np.mean([np.mean([v["rank"]for v in z],axis=0)for z in r],axis=0)if r else None
    return dict(folds=len(fs),groups=len(by),**output(dict(pairs=sum(v["pairs"]for _,_,v in fs),logPairs=sum(v["logPairs"]for _,_,v in fs),
            rankPairs=sum(v["rankPairs"]for _,_,v in fs),den=den,sse=sse,rank=rank),names))
def analysis(P):
    k=P["keys"];D=np.asarray([x[0]for x in k]);T=np.asarray([x[2]for x in k]);F1=np.asarray([x[5][0]for x in k]);F2=np.asarray([x[5][1]for x in k])
    S=np.asarray([x[6]for x in k]);order=np.asarray([x[4]for x in k]);all0=np.ones(len(k),bool)
    subsets={"all":all0}
    for label,v in (("q",P["q"]),("grade",P["grade"]),("p",order)):
        for x in sorted(set(v)):subsets[label+str(x)]=v==x
    for lab,v in (("source",S),("domain",D)):
        for x in sorted(set(v)):subsets[lab+":"+str(x)]=v==x
    out={"fixed":{name:output(metric(P,m),NAMES)for name,m in subsets.items()}}
    # Same Dq baseline, one monotone slope on group/Dq contrast.
    X=P["X"];r=P["Y"]-X[:,0];G=X[:,[NAMES.index(n)for n in COND]]-X[:,[0]]
    new=tuple("conditional"+n[0].upper()+n[1:]for n in COND)
    for name,group in (("domain",D),("source",S)):
        out0=collections.defaultdict(list);slopes=[];skips=0
        for H in sorted(set(group)):
            held=group==H;structures=set(T[held]);base=(~held)&~np.isin(T,list(structures))
            for fam in sorted(set(F1[held])|set(F2[held])):
                family=(F1==fam)|(F2==fam);train=base&~family;test=held&family&P["ok"]
                i,w=P["W"].get(train&P["ok"])
                if not len(i):skips+=1;continue
                dv=w@(G[i]**2);cov=w@(G[i]*r[i,None]);beta=np.maximum(0,np.divide(cov,dv,out=np.zeros_like(cov),where=dv>0))
                Z=X[:,[0]]+G*beta
                cs=np.sign(Z)
                if np.any(beta==0):cs[:,beta==0]=P["sign"][:,[0]]
                a=np.column_stack([X,Z]);sign=np.column_stack([P["sign"],cs])
                slopes.append(beta.tolist())
                for lab,m in subsets.items():
                    tt=m&test
                    if not np.any(tt):continue
                    out0[lab].append((H,fam,metric(P,tt,a,sign)))
        out["held:"+name]={lab:fold_summary(rs,NAMES+new)for lab,rs in out0.items()}
        out["fit:"+name]={"skips":skips,"slopes":{n:[float(np.min(v)),float(np.median(v)),float(np.max(v)),float(np.mean(v>0))]for n,v in zip(new,np.array(slopes).T)}}
    out["coverage"]={"pairs":len(k),"commonPositivePairs":int(P["ok"].sum()),"actualRankPairs":int(np.sum(P["tgt"]!=0)),
      "predictionUnresolvedRanks":dict(zip(NAMES,map(int,np.sum(P["unknown"]&(P["tgt"]!=0)[:,None],axis=0)))),
      "detailed":P["coverage"]}
    return out
def main():
    parser=argparse.ArgumentParser();parser.add_argument("--repo",type=Path,required=True);parser.add_argument("--expected",type=Path);parser.add_argument("--out",type=Path);parser.add_argument("--verbose",action="store_true");a=parser.parse_args()
    B.configure(a.repo);B.source(PACK+"grouped_mantissa.py")
    db=load_profiles();P=build(db);z=analysis(P)
    data={"scope":"Archived 15-model local coefficient errors, same leading grade and distinct method family. No new ODE solves.",
          "inputSHA256":B.PIN,"grade3ProfileSHA256":hashlib.sha256(B.canonical(db)).hexdigest(),"result":z}
    raw=B.canonical(data);e={"rawSHA256":hashlib.sha256(raw).hexdigest(),"rawBytes":len(raw),"gzipBytes":len(gzip.compress(raw,mtime=0)),
        "grade3ProfileSHA256":data["grade3ProfileSHA256"],"inputSHA256":B.PIN}
    if a.expected:assert json.loads(a.expected.read_bytes())==e;print("EXPECTED PASS",flush=True)
    if a.out:a.out.write_bytes(gzip.compress(raw,mtime=0)if a.out.suffix==".gz"else raw)
    print("RECEIPT "+json.dumps(e,sort_keys=True,separators=(",",":")),flush=True)
    if a.verbose:print("RESULT "+raw.decode().strip(),flush=True)
    else:
        x={"coverage":z["coverage"],"fit":{k:v for k,v in z.items()if k.startswith("fit:")},
            "scores":{k:{n:v for n,v in d.items()if n in ("all","q11","q24","q53")or n.startswith("grade")or n.startswith("source:")}for k,d in z.items()if k=="fixed"or k.startswith("held:")}}
        print("SUMMARY "+json.dumps(x,sort_keys=True,separators=(",",":")),flush=True)
    return data
if __name__=="__main__":main()
