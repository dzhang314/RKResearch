#!/usr/bin/env python3
"""Outward real scalar-and-three-reverse-row data for a nonflat late repeat."""
import importlib.util
from hashlib import sha256
from identities import verify
import sys
from math import prod
from itertools import combinations, permutations
from pathlib import Path
from fractions import Fraction as F

srcpath=Path(__file__).resolve().parent.parent/"dirk14-degree-seven-c2-two-anchor-nontilt-old-fixture"
assert sha256((srcpath/"SHA256SUMS").read_bytes()).hexdigest()=="8c5273bc9b73c8fd2e749c8c57a9c3dda29b8bf026bfeabf1d413edfa7ca4cb9"
sys.path.insert(0,str(srcpath))
spec=importlib.util.spec_from_file_location("nontilt_bank",srcpath/"replay.py")
src=importlib.util.module_from_spec(spec);spec.loader.exec_module(src)
sys.path.pop(0)
A,AD,arb,live,inv,dot=src.A,src.AD,src.arb,src.live,src.inv,src.dot
Xconst=src.finish()["X"]
# Refine the same original last-old contact along its certified sign branch.
oldcont=src.rootbase()["contact"]
olo,ohi=F(19,50),F(39,100)
ls=1 if oldcont(A(olo))[0]>0 else -1
assert live(oldcont(A(olo))[0]) and live(oldcont(A(ohi))[0])
assert (oldcont(A(olo))[0]>0) != (oldcont(A(ohi))[0]>0)
for j in range(82):
    om=(olo+ohi)/2
    ev=oldcont(A(om))[0]
    assert live(ev)
    if (1 if ev>0 else -1)==ls:olo=om
    else:ohi=om
oldz=arb(A((olo+ohi)/2),A((ohi-olo)/2))
assert live(oldcont(oldz)[1])
assert abs(oldz-Xconst[-1])<A("1e-17")
Xconst[-1]=oldz
xs=[1-Xconst[i]for i in (0,7,9,10,11)] # actual old literal copies
assert all(live(a-b)for i,a in enumerate(xs)for b in xs[i+1:])

def sm(q,start=None):
    if start is None:start=A(0)
    for x in q:start=x+start
    return start
def polyval(p,x):
    a=AD(0) if isinstance(x,AD) else A(0)
    for c in p[::-1]:a=a*x+c
    return a
def polypro(p,q):
    return [sm(p[i]*q[j-i] for i in range(len(p)) if 0<=j-i<len(q))
        for j in range(len(p)+len(q)-1)]
def evalder(p,x):
    return polyval([i*a for i,a in enumerate(p)][1:],x)
def ini(p,k=0):
    return sm(a/(i+k+1)for i,a in enumerate(p))
B=[A(1)]
for x in xs:
    B=polypro(B,[-x,A(1)])
LB=[ini(B,j)for j in range(9)]
L=[A(F(x,3003))for x in [7,-189,1575,-5775,10395,-9009,3003]]
eps=A(F(1,10**11))

def det(M,ad=False):
    n=len(M); a=AD(0) if ad else A(0)
    for s in permutations(range(n)):
        v=AD(1) if ad else A(1)
        for i,j in enumerate(s):v=v*M[i][j]
        a+=(-v if sum(s[i]>s[j]for i in range(n)for j in range(i+1,n))%2 else v)
    return a
def matrix(s,ids):
    ad=isinstance(s,AD)
    return [[(-s)*LB[i+j]+LB[i+j+1] for j in ids]for i in range(3)]+[
        [AD(LB[j]) if ad else LB[j] for j in ids]]
approx=A(F(2652833636,10**10))
ids=next(ij for ij in combinations(range(6),4) if live(det(matrix(approx,ij))))
def coefr(s):
    ad=isinstance(s,AD); z=AD(0)if ad else A(0); one=AD(1)if ad else A(1)
    mat=matrix(s,ids)
    a=det(mat,ad)
    assert live(a.v if ad else a)
    b=[z,z,z,one]
    rr=[z for _ in range(7)]
    for c,j in enumerate(ids):
        rr[j]=det([[b[i]if k==c else mat[i][k]for k in range(4)]for i in range(4)],ad)/a
    return rr
def qpol(s):
    r=coefr(s)
    k=[a*eps+b for a,b in zip(r,L)]
    Q=polypro([-s,AD(1)if isinstance(s,AD)else A(1)],k)
    return k,Q
def M(q,t):
    # Integrate B(X)*(Q(X)-Q(t))/(X-t), no divided argument even at a root.
    ad=isinstance(t,AD)
    val=AD(0)if ad else A(0)
    for j in range(1,len(q)):
        coeff=polyval([LB[j-1-k]for k in range(j)],t)
        val+=q[j]*coeff
    return val
def eqs(s,t):
    k,q=qpol(s)
    mt=M(q,t)
    h1=polyval(k,t)
    h2=mt*t*t*(t-3*s)-eps*s*s*(s-3*t) if not isinstance(s,AD) else mt*t*t*(t-3*s)-s*s*(s-3*t)*eps
    return [h1,h2]
def deriv(s,t):
    e=eqs(AD(s,1,0),AD(t,0,1))
    return [z.v for z in e],[[z.d,z.e]for z in e]

def root_pair():
    cs=[A("0.2652833635721903"),A("0.795850090716571")]; cs=[c.mid()for c in cs]
    for _ in range(4):
        f,j=deriv(*cs)
        ij=inv(j)
        cs=[(x-dot(row,f)).mid()for x,row in zip(cs,ij)]
    rad=A(F(1,10**16)); v=[arb(x,rad)for x in cs]
    f,j=deriv(*cs); pre=[[a.mid()for a in row]for row in inv(j)]
    _,JJ=deriv(*v)
    for i in range(2):
        assert sm(abs(A(i==j)-dot(pre[i],[JJ[k][j]for k in range(2)]))for j in range(2))<A(F(1,4))
        assert abs(dot(pre[i],f))<rad/4
    s,t=v
    assert A("0.26")<s<A("0.27") and A("0.79")<t<A("0.80")
    return s,t
def sgn(a):return 1 if a>0 else -1 if a<0 else 0

def cert():
    s,t=root_pair()
    rr=coefr(s)
    k,q=qpol(s)
    # All six non-dummy roots simple, with individual scalar weights live.
    cuts=[(F(63,1000),F(65,1000)),(F(203,1000),F(206,1000)),
          (F(394,1000),F(397,1000)),(F(603,1000),F(606,1000)),
          (F(795,1000),F(797,1000)),(F(934,1000),F(938,1000))]
    xx=[]
    for j,(a,b) in enumerate(cuts):
        sa,sb=sgn(polyval(k,A(a))),sgn(polyval(k,A(b)))
        assert sa*sb==-1
        if j==4:
            assert A(a)<t<A(b); xx.append(t);continue
        for _ in range(27):
            c=(a+b)/2; csign=sgn(polyval(k,A(c)))
            if not csign:break
            if csign==sa:a=c
            else:b=c
        xx.append(arb(A((a+b)/2),A((b-a)/2)))
    total=xs+[s]+xx
    assert all(live(a-b)for i,a in enumerate(total)for b in total[i+1:])
    nodes=[s]+xx
    def recip(j):
        u=nodes[j]
        return prod((u-v for i,v in enumerate(nodes)if i!=j),start=A(1))*polyval(B,u)
    def mm(j):
        a=[A(1)]
        for i,v in enumerate(nodes):
            if i!=j:a=polypro(a,[-v,A(1)])
        return sm(c*LB[i]for i,c in enumerate(a))
    assert all(live(recip(j))for j in range(7))
    w=[mm(j)/recip(j)for j in range(1,7)]
    assert all(a>0 for a in w)
    a=A(1)
    pool=eps/recip(0); b=pool-a; wt=w[4]
    assert live(pool) and a!=0 and b<0 and wt>0
    tap=t*t/(2*(t-s))
    ht=tap/a
    kap=wt*ht*recip(5)
    hs=kap/recip(0)/b
    rb=-(pool/b)*s*s/(2*(t-s))
    hb=a*b/pool*(hs-rb/b)
    sb=s-rb-hb
    assert all(live(x)for x in (tap,t-tap,hs,rb,hb,sb))
    aa=[[s],[tap,t-tap],[hb,rb,sb]]
    ws=[a,wt,b]
    # These signs are physical literal tap guards. Polynomial equalities in
    # the proof use only the isolated roots and exact algebra, no tolerance.
    print("retained non-tilted twelve-old bank, old pure clocks separated from all seven new labels")
    print("joint repeated-head/proper-clock contraction passed (actual s,t and all pivots)")
    print("six positive scalar singleton weights; repeated pair individually live with nonzero pool")
    print("scalar degree 13 and exact degree-14 excess; both original top-correction weighted families")
    print("three chronological reverse rows (s,t,s), nonzero true return and both separate self taps")
    return locals()
if __name__=="__main__":
    verify()
    cert()
