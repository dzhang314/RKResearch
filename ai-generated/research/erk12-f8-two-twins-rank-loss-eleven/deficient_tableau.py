"""Literal signed 24 -> 20 splice; two independent complete rooted enumerations."""
from pathlib import Path
from hashlib import sha256
from fractions import Fraction as Q
from functools import lru_cache
from math import prod
import os,json
from deficient_literal import G,cl,z,o,p,lam,AB,ev,ip,dot,eq,out

n=16
R=[rr+[z]*(n-len(rr)) for rr in [[],[cl[1]],[],[cl[1]]]]
for g in G[2:]:
    rr=g[:2]+[z,z]+g[2:]
    R.append(rr+[z]*(n-len(rr)))
R=[[p*x for x in row]for row in R]
L=[o,o,-o,-o,lam[0]/2,lam[1]/2,lam[0]/2,lam[1]/2,*lam[2:]]
Y=[z,p*cl[1],z,p*cl[1],*[p*x for x in cl[2:]]]
# Old a_R=s: fold the negative old copy into the actual first s receiver.
mate=(15,5)
for row in R[4:]:
    for j,k in enumerate(mate):
        v=row[k]/L[k]
        row[j]+=v
        row[j+2]-=v
for i,row in enumerate(R):
    assert all(a.is_zero()for a in row[i:]) and row[14].is_zero() and row[15].is_zero()
    eq(sum(row,z),Y[i])
    for j,k in enumerate(mate):
        eq(row[j+2]/L[j+2],row[k]/L[k])
Froot=Path(os.environ.get("RK_RESEARCH_DIR",str(Path(__file__).resolve().parent.parent)))
file=Froot/"erk11-fourteen-joint-positive-shifts"/"opening.json"
assert sha256(file.read_bytes()).hexdigest()=="cecfcb9f06d3b9d59cee5b6a57a41e3116fdf649b01489feb5ffd148a3b533f8"
src=json.loads(file.read_text())
th=Q(3)
val=lambda r:sum(Q(x)*th**j for j,x in enumerate(r[0]))/sum(Q(x)*th**j for j,x in enumerate(r[1]))
assert all(val(v)for v in src["pivots"])
F0=[[val(x)/th for x in row]for row in src["A"]]
D0=[[val(x)*th**j for x in row]for j,row in enumerate(src["Pi"])]
assert D0[0]==[1]+[0]*7
assert list(map(sum,zip(*D0)))==[0]*7+[1]
assert [sum(v/Q(j+1)for j,v in enumerate(a))for a in zip(*D0)]==F0[-1]+[0]
F=[[AB(q)for q in a]for a in F0]
DF=[[AB(q)for q in a]for a in D0]
raw=F.copy()
ww=[z]*8
X=[1-y for y in Y]
for i in range(n-1,-1,-1):
    js=list(range(n-1,i,-1))
    B=[L[j]*R[j][i]/L[i]for j in js]
    h=[ev(ip(q),X[i])-dot(B,[ev(q,X[j])for j in js])for q in zip(*DF)]
    raw.append(h+B)
    ww.append(L[i])
loc=lambda i:8+n-1-i
ali={loc(i+2):loc(k)for i,k in enumerate(mate)}
ali.update({loc(14):0,loc(15):7})
A=[]; b=[]; wh={}
for i,row in enumerate(raw):
    assert len(row)==i
    f=[z]*len(A)
    for j,x in enumerate(row):
        f[wh[j]]+=x
    if i in ali:
        k=wh[i]=wh[ali[i]]
        for x,v in zip(f,A[k]+[z]*(len(f)-k)):
            eq(x,v)
        b[k]+=ww[i]
    else:
        assert all(any(0 not in x-y for x,y in zip(f,row+[z]*(len(f)-len(row))))for row in A)
        wh[i]=len(A)
        A.append(f)
        b.append(ww[i])
assert list(map(len,A))==list(range(20))
assert wh[loc(5)]!=wh[loc(7)] and wh[loc(4)]!=wh[loc(6)]
print("literal signed transpose, endpoint folds and negative a→s1 fold: 24→20 strict rows")

@lru_cache(None)
def size(t):return 1+sum(size(u)for u in t)
@lru_cache(None)
def fac(t):return size(t)*prod(fac(u)for u in t)
def name(t):return "["+"".join(map(name,t))+"]"
@lru_cache(None)
def attach(t):
    S={tuple(sorted(t+((),)))}
    for i,u in enumerate(t):
        S.update(tuple(sorted(t[:i]+(v,)+t[i+1:]))for v in attach(u))
    return frozenset(S)
@lru_cache(None)
def phi0(t):
    return [prod(v)for v in zip(*(flow0(w)for w in t))]if t else [Q(1)]*8
@lru_cache(None)
def flow0(t):
    return [sum(x*y for x,y in zip(row,phi0(t)))for row in F0]
@lru_cache(None)
def phi(t):
    return [prod(v)for v in zip(*(flow(w)for w in t))]if t else [o]*20
@lru_cache(None)
def flow(t):
    return [dot(row,phi(t))for row in A]

def census():
    T=[()]
    N=0
    m=0
    for s in range(1,12):
        for t in T:
            if s<=5:
                model=[sum(x*y for x,y in zip(row,phi0(t)))for row in D0]
                assert model==[Q(0)]*(s-1)+[Q(s,fac(t))]+[Q(0)]*(5-s)
                m+=1
            eq(dot(b,phi(t))*fac(t),o)
        N+=len(T)
        T=sorted({u for t in T for u in attach(t)})
    assert m==17 and N==3047 and len(T)==4766
    b0=[]
    for t in T:
        e=dot(b,phi(t))*fac(t)-o
        if 0 not in e:
            b0.append((name(t),e))
    assert b0
    name0,e0=b0[0]
    print("all 17 exact forward size≤5 inputs; 3047 literal ordinary rooted checks through order eleven")
    print("size-twelve separated",len(b0),"of",len(T),"first",name0,out(e0))
    return name0

if __name__=="__main__":
    census()
