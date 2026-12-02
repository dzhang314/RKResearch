"""Strict literal 24->20 attachment and all original ordinary trees through ten."""
from shifted6_literal import G,cl as c,R as Q,o,z,p,ip,ev,dot,mass,Xy as Y,ck
from fractions import Fraction
from hashlib import sha256
from pathlib import Path
from functools import lru_cache
from math import prod
import os,json

n=16
R=[rr+[z]*(n-len(rr))for rr in [[],[c[1]],[],[c[1]]]]
for g in G[2:]:
    rr=g[:2]+[z,z]+g[2:]
    R.append(rr+[z]*(n-len(rr)))
R=[[p*x for x in row]for row in R]
L=[o,o,-o,-o,mass[0]/2,mass[1],mass[0]/2,*mass[2:9],mass[10],mass[9]]
y=[z,p*c[1],z,p*c[1],*[p*x for x in c[2:]]]
mate=(15,11)
for row in R[4:]:
    for i,k in enumerate(mate):
        x=row[k]/L[k]
        row[i]+=x;row[i+2]-=x
for i,row in enumerate(R):
    assert all(v.is_zero()for v in row[i:])and row[14].is_zero()and row[15].is_zero()
    ck(sum(row),y[i])
    for i,k in enumerate(mate):ck(row[i+2]/L[i+2],row[k]/L[k])
base=Path(os.environ.get("RK_RESEARCH_DIR",str(Path(__file__).resolve().parent.parent)))
file=base/"erk11-fourteen-joint-positive-shifts"/"opening.json"
assert sha256(file.read_bytes()).hexdigest()=="cecfcb9f06d3b9d59cee5b6a57a41e3116fdf649b01489feb5ffd148a3b533f8"
src=json.loads(file.read_text())
th=Fraction(3)
val=lambda r:sum(Fraction(x)*th**j for j,x in enumerate(r[0]))/sum(Fraction(x)*th**j for j,x in enumerate(r[1]))
assert all(val(v)for v in src["pivots"])
F=[[Q(val(x)/th)for x in row]for row in src["A"]]
DF=[[Q(val(x)*th**j)for x in row]for j,row in enumerate(src["Pi"])]
for x,v in zip([v[0]for v in zip(*DF)],[o]+[z]*7):ck(x,v)
for x,v in zip([sum(v)for v in zip(*DF)],[z]*7+[o]):ck(x,v)
for x,v in zip([ev(ip(v),o)for v in zip(*DF)],F[-1]+[z]):ck(x,v)
raw=F.copy();ww=[z]*8
X=[1-v for v in y]
for i in range(n-1,-1,-1):
    jss=list(range(n-1,i,-1))
    B=[L[j]*R[j][i]/L[i]for j in jss]
    h=[ev(ip(q),X[i])-dot(B,[ev(q,X[j])for j in jss])for q in zip(*DF)]
    raw.append(h+B);ww.append(L[i])
loc=lambda i:8+n-1-i
ali={loc(i+2):loc(k)for i,k in enumerate(mate)}
ali.update({loc(14):0,loc(15):7})
A=[];b=[];wh={}
for i,row in enumerate(raw):
    assert len(row)==i
    f=[z]*len(A)
    for j,x in enumerate(row):f[wh[j]]+=x
    if i in ali:
        k=wh[i]=wh[ali[i]]
        for x,v in zip(f,A[k]+[z]*(len(f)-k)):ck(x,v)
        b[k]+=ww[i]
    else:
        assert all(any(0 not in x-y for x,y in zip(f,row+[z]*(len(f)-len(row))))for row in A)
        wh[i]=len(A);A.append(f);b.append(ww[i])
assert list(map(len,A))==list(range(20))
print("literal strict 24→20 actual fusions, all remaining rows distinct")

@lru_cache(None)
def size(t):return 1+sum(size(u)for u in t)
@lru_cache(None)
def fac(t):return size(t)*prod(fac(u)for u in t)
def name(t):return "["+"".join(map(name,t))+"]"
@lru_cache(None)
def attach(t):
    S={tuple(sorted(t+((),)))}
    for i,u in enumerate(t):S.update(tuple(sorted(t[:i]+(v,)+t[i+1:]))for v in attach(u))
    return frozenset(S)
@lru_cache(None)
def phi(t):return [prod(x)for x in zip(*(flow(u)for u in t))]if t else [o]*20
@lru_cache(None)
def flow(t):return [dot(row,phi(t))for row in A]
def census():
    N=0;T=[()]
    for j in range(1,12):
        for t in T:ck(dot(b,phi(t))*fac(t),o)
        N+=len(T);T=sorted({u for t in T for u in attach(t)})
    assert N==3047 and len(T)==4766
    print("independent literal outward check of all 3047 original ordinary relations through eleven")
    bad=0;first=None
    for t in T:
        e=dot(b,phi(t))*fac(t)-o
        if 0 not in e:
            bad+=1
            if first is None:first=name(t),e.str(15,radius=False)
    assert first is not None
    print("original size-twelve separation",bad,'of',len(T),'first',*first)

if __name__=="__main__":census()
