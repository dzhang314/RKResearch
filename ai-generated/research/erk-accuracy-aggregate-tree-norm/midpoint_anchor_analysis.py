"""Paired anchor results and no-fit leakage-ratio prediction."""
import gzip,json,statistics,math
from pathlib import Path
from fractions import Fraction as Q
from itertools import combinations

def main():
    d=json.loads(gzip.decompress(Path(__file__).with_name("midpoint-anchor-probe.json.gz").read_bytes()))
    for p,v in d.items():
        R=v["rows"];print("order",p,len(R))
        for mode in ("storage","arithmetic","combined","total"):
            a=[(float(r[mode]),float(r["direct_"+mode])) for r in R]
            rat=[x/y for x,y in a if y>0]
            print(mode,statistics.median(rat),[sum(x<y for x,y in a),sum(x==y for x,y in a),sum(x>y for x,y in a)])
        for q in (24,53,113,256):
            r=[x for x in R if x["q"]==q]
            print("precision",q,"median total ratio",statistics.median(float(x["total"])/float(x["direct_total"]) for x in r if float(x["direct_total"])>0))
        groups={}
        for r in R:groups.setdefault((r["model"],r["q"]),[]).append(r)
        for key in ("grade2","weighted_linf","b_l1"):
            num=den=0;wins=n=lp=0
            for group in groups.values():
                for a,b in combinations(group,2):
                    x,y=(float(Q(v["scores"][f'{r["label"]}/{r["q"]}'][key])) for r in (a,b))
                    u,w=(float(r["storage"]) for r in (a,b))
                    if u==w:continue
                    n+=1;wins+=0.5 if x==y else int((x<y)==(u<w))
                    if min(x,y,u,w)>0:
                        l=math.log(u/w);m=math.log(x/y);num+=(l-m)**2;den+=l*l;lp+=1
            print(key,"concordance",wins/n,"R2",1-num/den,"log pairs",lp)
if __name__=="__main__":main()
