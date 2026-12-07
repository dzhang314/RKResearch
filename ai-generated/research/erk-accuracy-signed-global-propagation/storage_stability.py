#!/usr/bin/env python3
"""Exact frozen-linear stability diagnostic for the severe archived q11 outlier."""
import argparse,gzip,hashlib,json,math
from pathlib import Path
from fractions import Fraction as Q
MEM="erk-accuracy-memory-electrodiffusion-holdout/"
def box(x):return tuple(map(Q,x)) if isinstance(x,list) else (Q(x),)*2
def add(a,b):return a[0]+b[0],a[1]+b[1]
def mul(a,b):
    v=[x*y for x in a for y in b]
    return min(v),max(v)
def isum(a):
    ans=box("0")
    for x in a:ans=add(ans,x)
    return ans
def chain_coefficients(table):
    A,b=table;A=[[box(x)for x in row]for row in A];b=list(map(box,b))
    s=len(b);v=[box("1")]*s;c=[box("1")]
    for k in range(1,s+1):
        c.append(isum(mul(x,y)for x,y in zip(b,v)))
        v=[isum(mul(x,v[j])for j,x in enumerate(row))for row in A]
    return c
def horner(c,z):
    v=box("0")
    for a in reversed(c):v=add(mul(v,z),a)
    return v
def bracket6(v):
    # Exact directed decimal display; all strict assertions use the full rationals.
    k=10**6
    a=math.floor(v[0]*k);b=math.ceil(v[1]*k)
    return [a,b]
def main():
    a=argparse.ArgumentParser();a.add_argument("--repo",type=Path,required=True);a.add_argument("--expected",type=Path)
    arg=a.parse_args();pins={}
    def read(k):
        f=arg.repo/(MEM+k);pins[MEM+k]=hashlib.sha256(f.read_bytes()).hexdigest()
        return json.load(gzip.open(f,"rt")if f.suffix==".gz"else f.open())
    m=next(m for m in read("catalog.json")if m["id"]=="gle-exponential-memory")
    assert Q(m["h"])==Q(1,32)
    assert m["variables"]==["q","p","z0","z1","z2"]
    # Independent exact reconstruction of the field and Jacobian structure.
    expected=[
      {((1,)):Q(1)},
      {(0,):Q(1),(0,0,0):Q(-1),(2,):Q(1),(3,):Q(1,2),(4,):Q(1,4)},
      {(1,):Q(-1),(2,):Q(-1)},
      {(1,):Q(-1,2),(3,):Q(-4)},
      {(1,):Q(-1,4),(4,):Q(-16)}]
    actual=[{tuple(mon):Q(c)for c,mon in row}for row in m["monomials"]]
    assert actual==expected
    # Characteristic polynomial for k=1-3q^2 in every real state:
    # P_k(x)=(x^2-k) prod(x+a) + x sum(ell_i^2 prod_{j!=i}(x+a_j)).
    a0=(Q(1),Q(4),Q(16));ell=(Q(1),Q(1,2),Q(1,4))
    def prod(x):return math.prod(x)
    def P(x,k):
        return (x*x-k)*prod(x+a for a in a0)+x*sum(ell[i]**2*prod(x+a for j,a in enumerate(a0)if i!=j)for i in range(3))
    lo,hi=Q(-16),Q(-1599,100)
    # At lo the first term vanishes, so P is independent of k.
    # At hi the product of (x+a) is positive, k<=1 gives P_k>=P_1.
    assert prod(lo+a for a in a0)==0 and P(lo,Q(1))==-180
    assert prod(hi+a for a in a0)>0 and P(hi,Q(1))>0
    mid=next(m for m in read("format-tables.json.gz")if m["id"]=="TanYam7")
    tables={"intended":mid["intervals"],**{q:mid["rounded"][q]for q in ("11","24","53","113")}}
    bds={}
    for n,T in tables.items():
        c=chain_coefficients(T);d={}
        for div in (1,2):
            z=(lo*Q(m["h"])/div,hi*Q(m["h"])/div);v=horner(c,z)
            if n=="11"and div==1:assert v[1]<-1
            else:assert -1<v[0]<=v[1]<1
            d[str(div)]=bracket6(v)
        bds[n]=d
    o=next(r for r in read("global-observations.json.gz")if r["id"]==m["id"])
    obs={str(r["div"]):dict(truncation=r["truncation"],**r["formats"]["11"])for r in o["observations"]if r["method"]=="TanYam7"}
    assert set(obs)=={"1","2"} and obs["1"]["total"]>1000 and obs["2"]["total"]<Q(1,10)
    result={"inputSHA256":pins,"characteristicSigns":{"lowerEigenvalue":str(lo),"upperEigenvalue":str(hi),"Plo":str(P(lo,Q(1))),"P1hi":str(P(hi,Q(1)))},
            "stabilityEnclosureTimes1e6":bds,"observedQ11":obs}
    raw=(json.dumps(result,sort_keys=True,separators=(",",":"),allow_nan=False)+"\n").encode()
    sha=hashlib.sha256(raw).hexdigest()
    if arg.expected:assert json.loads(arg.expected.read_bytes())=={"rawSHA256":sha,"result":result}
    print("RESULT "+raw.decode().strip());print("SHA256 "+sha);print("PASS")
if __name__=="__main__":main()
