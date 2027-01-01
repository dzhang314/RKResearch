"""No-fit within-order, precision and problem pairwise score comparisons."""
from fractions import Fraction as Q
from itertools import combinations
from collections import defaultdict
from statistics import median
from math import log,sqrt
from pathlib import Path
import json,gzip

def main():
    data=json.loads(gzip.decompress(Path(__file__).with_name("midpoint-storage-probe.json.gz").read_bytes()))
    preds=["b_l1","b_l2","storage_l1","grade1","grade2","weighted_linf"]
    for p,block in data.items():
        groups=defaultdict(list)
        for r in block["rows"]:
            raw=block["scores"][f"{r['label']}/{r['q']}"]
            z={k:float(Q(raw[k])) for k in ("b_l1","storage_l1","weighted_linf")}
            z["b_l2"]=sqrt(float(Q(raw["b_l2_squared"])))
            z["grade1"]=float(Q(raw["residual_max"][0]))
            z["grade2"]=float(Q(raw["residual_max"][1]))
            groups[r["model"],r["q"]].append((r,z))
        print("order",p)
        for target in ("storage","arithmetic","combined"):
            print(target)
            for pred in preds:
                cnt=right=lp=0;sse=den=0
                for group in groups.values():
                    for (a,z),(b,w) in combinations(group,2):
                        u,v=float(a[target]),float(b[target]);x,y=z[pred],w[pred]
                        if u==v:continue
                        cnt+=1
                        right+=(0.5 if x==y else int((x<y)==(u<v)))
                        if min(u,v,x,y)>0:
                            l=log(u/v);m=log(x/y);sse+=(l-m)**2;den+=l*l;lp+=1
                print(f"  {pred:14s} concordance {right/cnt:7.3f}  no-fit R2 {1-sse/den:7.3f}  log pairs {lp}/{cnt}")
        for q in (24,53,113,256):
            rs=[r for r in block["rows"] if r["q"]==q]
            print(q,"storage exceeds arithmetic",sum(float(r["storage"])>float(r["arithmetic"]) for r in rs),"/",len(rs),
                  "median storage/arithmetic",median(float(r["storage"])/float(r["arithmetic"]) for r in rs if float(r["arithmetic"])>0))
if __name__=="__main__":main()
