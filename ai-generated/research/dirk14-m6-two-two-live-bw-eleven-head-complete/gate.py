"""Independent rational trace and finite interface sanity checks for the written join."""
from fractions import Fraction as Q
from itertools import combinations, product, permutations
import sys
mode=sys.argv[1]
assert mode in ("fast","direct")

def dot(a,b):return sum(x*y for x,y in zip(a,b,strict=True))
def mul(a,b):return tuple(x*y for x,y in zip(a,b,strict=True))
def add(a,b):return tuple(x+y for x,y in zip(a,b,strict=True))
def sc(a,s):return tuple(s*x for x in a)

def det(m):
    n=len(m)
    val=0
    for p in permutations(range(n)):
        z=(-1)**sum(i<j and p[i]>p[j] for i in range(n) for j in range(n))
        for i,c in enumerate(p):z*=m[i][c]
        val+=z
    return val

def rank(rows,w):
    if mode=="direct":
        for j in range(min(len(rows),w),0,-1):
            for v in combinations(rows,j):
                for cols in combinations(range(w),j):
                    if det([[r[k] for k in cols] for r in v]):return j
        return 0
    basis=[]
    for raw in rows:
        r=list(map(Q,raw))
        for p,b in basis:r=list(add(r,sc(b,-r[p])))
        p=next((i for i,x in enumerate(r) if x),None)
        if p is not None:basis.append((p,sc(r,1/r[p])))
    return len(basis)

def pi(a,d,p):
    if mode=="fast":return tuple(v-a[p]*w/d[p] for j,(v,w) in enumerate(zip(a,d,strict=True)) if j!=p)
    ds=tuple(Q(j==p) for j in range(len(d)))
    # Reconstruct the original input satisfying the d equation, one column at a time.
    ans=[]
    for i in range(len(a)):
        if i==p:continue
        col=tuple(Q(j==i) for j in range(len(d)))
        col=add(col,sc(ds,-d[i]/d[p]))
        assert dot(d,col)==0
        ans.append(dot(a,col))
    return tuple(ans)

for f,z,r,la in product((Q(1),Q(-7,3)),(Q(2),Q(-3,5)),(Q(0),Q(5),Q(-3,5)),(Q(0),Q(8,7))):
    b=(Q(1,56),Q(2),Q(5),Q(3),Q(-3))
    unit=(Q(1),)*5; w=(Q(0),z,z,r,r); h=(Q(0),Q(0),Q(0),Q(1),Q(1))
    g=-f/z; v=add(w,sc(h,la)); Z=add(unit,sc(w,-1/z))
    e1=(Q(1),Q(0),Q(0),Q(0),Q(0))
    d=(Q(0),Q(1),Q(-1),Q(0),Q(0))
    e=(Q(0),Q(0),Q(0),Q(1),Q(-1))
    B=lambda x,y:dot(b,mul(x,y))
    assert B(Z,unit)==Q(1,56) and B(Z,w)==B(Z,h)==0
    assert all(B(h,q)==0 for q in (unit,w,h))
    cov=add(mul(b,add(sc(unit,f),sc(v,g))),sc(e1,-f/56))
    assert all(dot(cov,q)==0 for q in (unit,w,h))
    assert rank((d,e,cov),5)==2
    p=1
    bc=pi(b,d,p);vbc=pi(mul(b,v),d,p);kc=pi(cov,d,p)
    assert rank((pi(e,d,p),kc),4)==1
    assert kc[1:]==add(sc(bc,f),sc(vbc,g))[1:]
print("24 exact signed origin controls: genuine radical allowed; dual projection preserves the charged nonliteral law.")

templates={
    "homogeneous":      ((2,4,5),(0,0,7),(3,6,-2),(0,0,9)),
    "nonformal":        ((2,4,22),(0,3,12),(3,-1,5),(0,5,20)),
    "nonformal-zero-f": ((2,4,8),(0,3,6),(3,-1,-2),(0,5,10)),
    "formal-headless":  ((2,0,5),(0,0,7),(3,0,-2),(0,0,9)),
    "formal-dependent": ((2,10,5),(0,14,7),(3,-4,-2),(0,18,9)),
    "formal-headed":    ((2,4,5),(0,3,11),(3,-1,-2),(0,5,9)),
}
for family,raw in templates.items():
    for rc in permutations(raw):
        rows=list(tuple(map(Q,r)) for r in rc)
        p=next(i for i,r in enumerate(rows) if r[0])
        lead=rows[p]
        for i in range(p+1,len(rows)):
            rows[i]=add(rows[i],sc(lead,-rows[i][0]/lead[0]))
        assert rows[p]==lead
        assert all((i==p)==bool(v[0]) for i,v in enumerate(rows))
        pure=[]
        for i,v in enumerate(rows):
            if i==p:continue
            v=v[1:]
            if rank(pure+[v],2)>len(pure):pure.append(v)
        assert 1<=len(pure)<=2
        assert len(pure)==(2 if family=="formal-headed" else 1)
        assert rank(raw,3)==1+len(pure)
        if family in ("formal-dependent","formal-headless","nonformal-zero-f"):
            assert all(r[1]*lead[2]==r[2]*lead[1] for r in rows)
print("144 literal carrier order controls: keep one weighted entry, causal pure rank one or two, dependent zero coefficient cases retained.")

phases=("before-fourth","before-fifth","after-fifth")
classes=("homogeneous","origin","proper-headless-zero","proper-headless-dependent","proper-headed",
         "nonformal-zero-f","nonformal-charged")
events=("new-exterior","new-clean","extra-unit","marked-repeat","pure-U","pure-dependent","pure-independent")
pure_options={
 "homogeneous":{"pure-U"},
 "origin":{"pure-independent"},
 "proper-headless-zero":{"pure-U"},
 "proper-headless-dependent":{"pure-dependent"},
 "proper-headed":{"pure-U","pure-dependent","pure-independent"},
 "nonformal-zero-f":{"pure-dependent"},
 "nonformal-charged":{"pure-independent"},
}
base=set(events[:4])
if mode=="fast":
    ledger={(p,c,e) for p,c in product(phases,classes) for e in base|pure_options[c]}
else:
    ledger=set()
    for c,p,e in product(classes,phases,events):
        if e in events[:4] or e in pure_options[c]:ledger.add((p,c,e))
assert len(ledger)==111
assert {(p,c,e) for p,c,e in ledger if c=="nonformal-charged" and (p,e) in {
    ("before-fourth","extra-unit"),("before-fourth","pure-independent"),("before-fifth","pure-independent")
}}=={
    ("before-fourth","nonformal-charged","extra-unit"),
    ("before-fourth","nonformal-charged","pure-independent"),
    ("before-fifth","nonformal-charged","pure-independent"),
}
print("111 local phase interfaces: only three charged nonformal free-scale leaves require the new arithmetic.")
