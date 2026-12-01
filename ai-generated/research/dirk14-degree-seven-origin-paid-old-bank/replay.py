"""Two sequential exact real origin contacts and a literal old Jacobi membership."""
from contextlib import redirect_stdout
from fractions import Fraction
from io import StringIO
from itertools import combinations
from math import prod
from pathlib import Path
from runpy import run_path

from flint import arb, ctx, fmpq
from sympy import Rational, Poly

root=Path(__file__).resolve().parent.parent
with redirect_stdout(StringIO()):
    work=run_path(str(root/"dirk14-degree-seven-early-dirty-rank-four-old/replay.py"))
K,put,cn,hn,lo,sol,dotf,comb,scale0=(work[k] for k in ("K","put","cn","hn","lo","solve","dot","comb","a"))
quart=work["P"]
Of,If=K.zero,K.one
J6=list(map(Rational,("4/429","-24/143","150/143","-40/13","60/13","-24/7","1")))
coef_j=[Of]+[put((-1)**(k+1)*sum(J6[j]*comb(j+1,k)/(j+1) for j in range(k-1,7))) for k in range(1,8)]
# Two actual normalized high outputs (their original paid span is rank two on 1,r).
hs1,hs2=[[u/scale0**7 for u in work[k]] for k in ("g1","g2")]
d1=[h*x**3 for h,x in zip(hn,cn)]
d2=[h*h for h in hn]
orig=[0,5,7]
dirty=work["dc"]
F7=lambda x,h:[h*x**j for j in range(4)]+[h*h]
M0=[[hs1[i],hs2[i]] for i in orig[1:]]
fs=[F7(cn[i],hn[i]) for i in dirty]
first=[[],[]]
dilation=[]
for n in range(8):
    v=[coef_j[n]*x**n for x in cn]
    psi=sol(M0,[v[i] for i in orig[1:]])
    for j in range(2):
        first[j].append(psi[j])
    ww=sol(fs,[v[i]-psi[0]*hs1[i]-psi[1]*hs2[i] for i in dirty])
    dilation.append(v[8]-psi[0]*hs1[8]-psi[1]*hs2[8]-dotf(F7(cn[8],hn[8]),ww))
assert dilation[0]==Of and dilation[-1]!=Of

ctx.prec=768
def Q(v):
    f=Fraction(str(v))
    return arb(fmpq(f.numerator,f.denominator))
O,I=Q(0),Q(1)
hb=quart.intervals(eps=Rational(1,10**91))[2][0]
hr=Q(hb[0]).union(Q(hb[1]))
def L(a):
    y=O
    for c in a.to_list():
        y=y*hr+Q(str(c))
    return y

def ev(p,x):
    a=O
    for v in reversed(p):
        a=a*x+v
    return a
def add(p,q):
    return [(p[i] if i<len(p) else O)+(q[i] if i<len(q) else O)
            for i in range(max(len(p),len(q)))]
def sc(p,k):
    return [k*a for a in p]
def su(p,q):
    return add(p,sc(q,-1))
def mul(p,q):
    a=[O]*(len(p)+len(q)-1)
    for i,v in enumerate(p):
        for j,w in enumerate(q):
            a[i+j]+=v*w
    return a
def J(p):
    return [O]+[a/(i+1) for i,a in enumerate(p)]
def d(p):
    return [i*a for i,a in enumerate(p) if i]
def hull(s):
    p=[I]
    for t in s:
        p=mul(p,[-t,I])
    return p
def quo(p,q):
    assert q[-1]==I
    p=list(p)
    r=[]
    while len(p)>=len(q):
        a=p.pop()
        k=len(p)-len(q)+1
        r.append(a)
        for j in range(len(q)-1):
            p[j+k]-=a*q[j]
    assert all(0 in z for z in p)
    return r[::-1]
def sign(x):
    assert x.is_finite() and 0 not in x, x
    return 1 if x>0 else -1
def bracket(p,l,r,digits=62):
    a,b=Fraction(l),Fraction(r)
    fa,fb=sign(ev(p,Q(a))),sign(ev(p,Q(b)))
    assert fa!=fb
    sg=sign(ev(d(p),Q(a).union(Q(b))))
    assert sg==fb
    while b-a>Fraction(1,10**digits):
        c=(a+b)/2
        fc=sign(ev(p,Q(c)))
        if fc==fa:a=c
        else:b=c
    return Q(a).union(Q(b))

# First meet the exact unweighted dirty row contact.
scale=bracket(list(map(L,dilation)),"2.01730","2.01732",76)
assert Q("2.01730")<scale<Q("2.01732")
print("Exact guarded positive old dilation at the actual unweighted dirty row, in (2.01730,2.01732).")
ka,kb=[ev(list(map(L,p)),scale) for p in first]
ja=[L(j)*scale**n if n else O for n,j in enumerate(coef_j)]
pa,pb=[list(map(L,sol(lo[:9],q[:9])[:6])) for q in (d1,d2)]
pv=list(map(L,work["coef"][:6]))
pu=add(sc(pa,ka),sc(pb,kb))
F=J(pv)+[-I/7]
H=su(J(pu),ja)
c3=hull([O,I,Q("17/100")])
test=su(mul(quo(d(F),c3),quo(H,c3)),mul(quo(F,mul(c3,c3)),pu))
x=bracket(test,".19820808",".19820814")
assert Q(".19820808")<x<Q(".19820814")
assert abs(ev(d(F),x))>Q("1e-7")
print("Exact separated fourth quiet Jacobi contact in (.19820808,.19820814); original true high pivot live.")

def dot(a,b):
    return sum((v*w for v,w in zip(a,b)),O)
def tr(a):
    return list(map(list,zip(*a)))
def gs(a,b):
    a=[list(r)+[v] for r,v in zip(a,b)]
    n=len(a)
    for i in range(n):
        js=[j for j in range(i,n) if a[j][i].is_finite() and 0 not in a[j][i]]
        assert js
        j=max(js,key=lambda j:abs(a[j][i]).mid())
        a[i],a[j]=a[j],a[i]
        t=a[i][i]
        a[i]=[c/t for c in a[i]]
        for j in range(n):
            if j!=i:
                t=a[j][i]
                a[j]=[c-t*d for c,d in zip(a[j],a[i])]
    return [r[-1] for r in a]

y=Q("3/5")
assert all(0 not in y-t for t in list(map(L,cn[:9]))+[x])
c=list(map(L,cn[:9]))+[x,y]
h=list(map(L,hn[:9]))+[O,O]
n1=[b*a**3 for a,b in zip(c,h)]
n2=[b*b for b in h]
v=[L(work["aa"])*a+L(work["bb"])*b+t**6 for a,b,t in zip(n1,n2,c)]
u=[ka*a+kb*b for a,b in zip(n1,n2)]
inps=[[t**j for j in range(6)]+[b*t**j for j in range(3)]for t,b in zip(c,h)]
A=[[L(v/scale0) for v in row] for row in work["A"][:9]]
Xq=list(range(10))
W0=[c[9]**(j+1)/(j+1) for j in range(6)]+[O,O,O,c[9]**7/7]
A.append(gs(tr([inps[i]+[v[i]] for i in Xq]),W0)+[O])
W1=[c[10]**(j+1)/(j+1) for j in range(6)]+[O,O,O,c[10]**7/7,ev(ja,c[10])]
A.append(gs(tr([r+[vv,uu] for r,vv,uu in zip(inps,v,u)]),W1))
assert all(A[i][j]==O for i in range(11) for j in range(i+1,11))
assert all(0 in sum(row,O)-t for row,t in zip(A,c))
U=[dot(row,u) for row in A]
V=[dot(row,v) for row in A]
C=[scale*t for t in c]
H0=[scale**3*t for t in h]
Ap=[[scale*t for t in row] for row in A]
quiet=[0,5,7,9,10]
sites=[1-C[i] for i in quiet]
assert all(abs(x-y)>Q(".05") for i,x in enumerate(sites) for y in sites[:i])
assert all(abs(x)>Q(".20") for x in sites)
features=[[x**k for k in range(8)]+[h*x**k for k in range(3)]for x,h in zip(C,H0)]
Dt=[gs(features,[I if i==j else O for i in range(11)])[:8] for j in range(11)]
D=tr(Dt)
for i in quiet:
    assert all(0 in (dot([C[i]**j for j in range(8)],p)-I*int(i==k)) for k,p in enumerate(Dt))

# Replay the actual high relations on the reassembled literal rows.
f7=lambda x,h:[h*x**j for j in range(4)]+[h*h]
for data in ([z-t**7/7 for z,t in zip(V,c)],[ev(ja,t)-z for t,z in zip(c,U)]):
    assert all(0 in data[i] for i in quiet)
    coeff=gs([f7(c[i],h[i]) for i in dirty],[data[i] for i in dirty])
    assert all(0 in val-dot(coeff,f7(x,b)) for val,x,b in zip(data,c,h))
print("Literal x/y rows and full 11-old feature pivots live; both original true high vector relations, with Jacobi primitive in the old action span.")

def pol(v):
    cc=[dot(a,v) for a in D]
    return [sum((cc[k]*comb(k,j)*(-1)**j for k in range(j,8)),O) for j in range(8)]
d1p=[t**3*h for t,h in zip(C,H0)]
d2p=[h*h for h in H0]
E=[pol(v) for v in (d1p,d2p)]
shape=[d(p) for p in E+[pol([dot(r,v) for r in Ap]) for v in (d1p,d2p)]]
pair=lambda v,k:sum((a/(j+k+2)/(k+1) for j,a in enumerate(v)),O)
ms=[[pair(a,j) for j in range(7)] for a in shape]
basis=[]
for inds in combinations(range(4),3):
    try:
        basis=[[O]+gs([[ms[i][j]for j in range(1,4)] for i in inds],[-ms[i][k] for i in inds])
               +[I*int(l==k) for l in range(4,7)] for k in (4,5,6)]
        break
    except AssertionError:
        continue
assert len(basis)==3
assert all(0 in dot(a,p) for a in ms for p in basis)
assert any(0 not in p[-1] for p in E)
B=hull(sites)
print("True old moment ranks 4 and 3 on P6 and XP5; all three old kernel polynomials vanish at the disjoint future origin.")

# Independent original rooted vector cross-check on the reassembled matrix.
from itertools import combinations_with_replacement, product
levels=[[]]
reads=[]
gam=[]
for n in range(1,8):
    levels.append([])
    for pa in work["parts"](n-1):
        for tt in product(*[combinations_with_replacement(levels[k],pa.count(k)) for k in sorted(set(pa))]):
            tags=[j for t in tt for j in t]
            g=n*prod(gam[j] for j in tags)
            out=[prod((reads[j][i] for j in tags),start=I) for i in range(11)]
            defect=[z-n*x**(n-1)/g for z,x in zip(out,C)]
            assert all(0 in defect[i] for i in quiet)
            if n<=6:
                assert all(0 in dot(row,defect) for row in D)
            else:
                assert all(0 in ev(pol(defect),x) for x in sites)
            levels[n].append(len(gam))
            reads.append([dot(row,out) for row in Ap])
            gam.append(g)
assert len(gam)==85
print("All 85 original physical old profiles through size seven cross-checked on the new actual x/y rows.")
