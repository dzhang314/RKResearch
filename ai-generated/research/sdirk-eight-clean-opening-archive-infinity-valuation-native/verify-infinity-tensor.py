"""Read the diagonal-42 slice directly from the pinned original clock tensor."""
import argparse
import ast
from hashlib import sha256
from math import comb
from pathlib import Path
import re
import subprocess

PARENT="829520b596858d8c833821510a765a829fb55c59"
BASE="ai-generated/lean/RKCert/ReviewedNative"
INPUT="e681ccdfbd9e385ac956d98de007a98c3289e47f03bb4530f766d92a8a0f6cf5"
def check(repo):
    qs=[]; pins=[]
    for j in range(19):
        f=f"SDIRK8ValuationClockP{j:02d}.lean"
        raw=subprocess.check_output(["git","-C",str(repo),"show",f"{PARENT}:{BASE}/{f}"])
        txt=raw.decode()
        m=re.search(r"def q"+str(j)+r" : List ZP:=\s*(\[.*\])\s*\n\s*end ",txt,re.S)
        assert m,f
        a=ast.literal_eval(m.group(1)); assert all(isinstance(c,int) for r in a for c in r)
        qs.append(a);pins.append((sha256(raw).hexdigest(),f))
    digest=sha256("".join(f"{h}  {f}\n" for h,f in pins).encode()).hexdigest()
    assert digest==INPUT
    d=max(len(row) for q in qs for row in q)-1
    assert d==42 and [len(q) for q in qs]==list(range(19,0,-1))
    p=1031;u=559
    out=[0]*19
    for j,q in enumerate(qs):
        for a,row in enumerate(q):
            c=(row[d] if len(row)>d else 0)%p
            for k in range(a+1):
                out[j+k]=(out[j+k]+c*comb(a,k)*pow(u,a-k+j,p))%p
    fac=[0]*19
    for a in range(4):
        for b in range(4):
            fac[12+a+b]=(fac[12+a+b]+comb(3,a)*(-1)**(3-a)*comb(3,b)*2**b*(-1)**(3-b))%p
    assert out[-1]==79 and out==[912*c%p for c in fac] and 79*770%p==1
    print("parent",PARENT,"source aggregate",digest)
    print("tensor rows",*[len(q) for q in qs],"integer entries",sum(len(row) for q in qs for row in q))
    print("maximum diagonal index",d,"opposite cap",18)
    print("normalized t0 residues at U559, F1031:",out)
    print("factor: 912 V^12 (V-1)^3 (2V-1)^3; leading=79; unit witness=770")
    print("coefficient list sha256",sha256((" ".join(map(str,out))+"\n").encode()).hexdigest())
if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--repo",required=True,type=Path)
    check(p.parse_args().repo)
