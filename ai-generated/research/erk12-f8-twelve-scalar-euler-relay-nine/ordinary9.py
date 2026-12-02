"""Literal real algebraic F8 + twelve effective scalars, exact ordinary order nine."""
from functools import lru_cache
from itertools import product
from pathlib import Path
from hashlib import sha256
import json,os
from math import prod
from sympy import Rational as Q, Poly,Symbol
from flint import fmpq, fmpq_poly, arb, ctx
def mul(f,g):
    z=[Q(0)]*(len(f)+len(g)-1)
    for i,a in enumerate(f):
        for j,b in enumerate(g): z[i+j]+=a*b
    return z

def nodal(ys):
    ans=[Q(1)]
    for r in ys:ans=mul(ans,[-r,Q(1)])
    return ans

T=list(map(Q,['1/8','3/10','4/5','21/73','6/7','9/13','2/5','7/10','5/8','2/19']))
CI=[14320321996486350,41798908044472309,30591522498489460,217737558700489]
X=Symbol('x')
N=Poly(sum(c*X**i for i,c in enumerate(CI)),X)
assert N.is_irreducible
br=[('-139.12074701394','-139.12074701392'),
    ('-.718675082650415','-.718675082650409'),
    ('-.657801630307449','-.657801630307444')]
for a,b in br:
    assert N.eval(Q(a))*N.eval(Q(b))<0 and N.count_roots(Q(a),Q(b))==1
print('exact irreducible cubic: three disjoint rational signed real brackets')

MM=fmpq_poly(CI)
def qrat(x):
    t=Q(x)
    return fmpq(int(t.p),int(t.q))
def P(x):
    if isinstance(x,fmpq_poly):return x
    return fmpq_poly([qrat(x)])
Z,O=P(0),P(1)
k=fmpq_poly([0,1])
def mm(a,b):return (a*b)%MM
def iv(a):
    g,s,t=a.xgcd(MM)
    assert g==O
    return s
def div(a,b):return mm(a,iv(b))
def powv(a,j):
    v=O
    for _ in range(j):v=mm(v,a)
    return v
def dot(a,b):
    return sum((mm(x,y)for x,y in zip(a,b)if x and y),Z)
def muls(*a):
    v=O
    for x in a:v=mm(v,x)
    return v
def ir(x):return P(Q(1,x))
def solve(A,b):
    a=[list(v)+[q]for v,q in zip(A,b)];n=len(a)
    p=[]
    for i in range(n):
        r=next(j for j in range(i,n)if a[j][i])
        a[i],a[r]=a[r],a[i]
        f=iv(a[i][i]);p.append(a[i][i]);a[i]=[mm(v,f)for v in a[i]]
        for j in range(n):
            if j==i:continue
            f=a[j][i]
            a[j]=[x-mm(f,y)for x,y in zip(a[j],a[i])]
    return [row[-1]for row in a],p
def AB(q):
    if not isinstance(q,fmpq):q=qrat(q)
    return arb(q)
ctx.prec=230
bl,bh=map(Q,br[-1])
K0=AB((bl+bh)/2)+arb(0,AB((bh-bl)/2))
def ball(p):
    v=arb(0)
    for x in reversed(p.coeffs()):v=v*K0+AB(x)
    return v

FWD=None
def prep():
    mesh=[Q(0),Q(1),*T]
    quad=[sum(z/(j+1)for j,z in enumerate(nodal(mesh[:i]+mesh[i+1:])))/
          prod(c-x for j,x in enumerate(mesh)if j!=i)for i,c in enumerate(mesh)]
    assert all(quad)
    assert all(sum(w*x**n for w,x in zip(quad,mesh))==Q(1,n+1)for n in range(12))
    gg=[w*x*(x-1)*prod((x-y)for j,y in enumerate(T)if i!=j)for i,(x,w)in enumerate(zip(T,quad[2:]))]
    y=list(map(P,[x/T[0]for x in T]))
    H=[mm(P(-gg[0]/(2*g)),O+mm(k,x-O))for x,g in zip(y,gg)]
    assert H[0]==P(Q(-1,2))
    assert all(abs(ball(a))>AB(Q(13,100))for a in H)
    s,u=y[1:3];hs,hu=H[1:3]
    ps=mm(ir(2),powv(s,2))+hs
    e1=div(ps-mm(ir(3),powv(s,3)),hs)
    f1=div(-mm(ir(2),ps),hs)
    def E(x):return P(Q(2,3))+muls(div(x-O,s-O),e1-P(Q(2,3)))
    def F(x):return muls(div(x-O,s-O),f1)
    def target(x,h):
        return [mm(powv(x,2),ir(2))+h,mm(powv(x,3),ir(3))+mm(h,E(x)),mm(h,F(x))]
    V=[y,[mm(x,x)for x in y],H]
    pu,pivots=solve([row[:2]for row in V[:2]],target(u,hu)[:2])
    assert dot(pu,H[:2])==target(u,hu)[2]
    r0,piv=solve([row[:3]for row in V],target(y[3],H[3]))
    assert all(abs(ball(x))>AB(Q(1,10))for x in piv)
    G=[[],[O],[s-ps,ps],[u-sum(pu,Z),*pu]]
    for i in range(3,10):
        zz,_=solve([row[:3]for row in V],target(y[i],H[i]))
        G.append([y[i]-sum(zz,Z),*zz]+[Z]*(i-3))
    assert len(G)==11
    G0=[[],[O],[],[O],[]]
    # Keep the scalar origin column silent. All other rows fill through old +origin.
    for rr in G[2:]:
        G0.append(rr[:2]+[Z,Z,Z]+rr[2:])
    G0.append([O]+[Z]*13)       # physical late L: copy old a through all words
    G0.append([iv(P(T[0]))]+[Z]*14)
    assert [len(v)for v in G0] in (list(range(16)),[0,1,0,1,0,*range(5,16)])
    assert len(G0)==16
    y0=[Z,O,Z,O,Z,*y[1:],O,iv(P(T[0]))]
    assert len(y0)==16
    w=[O,O,-O,-O,P(quad[0]),*map(P,quad[3:]),P(quad[2]),P(quad[1])]
    assert len(w)==16 and all(w)
    for i,R in enumerate(G0):
        assert len(R)<=i and sum(R,Z)==y0[i]
        assert all((j>=len(R)or not R[j])for j in (2,3,4,14,15))
    print('live exact 12-node through-degree-11 rule, guarded affine envelope and first genuine cubic gate')

    def apply(R,v):return [dot(row,v)for row in R]
    V={"":([O]*16, O)}
    for n in range(1,6):
        for Ls in product("LY",repeat=n):
            A=''.join(Ls);p,N0=V[A[1:]]
            V[A]=(apply(G0,p),mm(N0,ir(n)))if A[0]=='L' else ([mm(a,b)for a,b in zip(y0,p)],N0)
    scalar=[1,*range(5,14)]
    assert len(scalar)==10
    for word,(vec,b0) in V.items():
        n=len(word)
        assert vec[1]==vec[3]==vec[14]
        if n==0:continue
        assert not vec[0] and not vec[2] and not vec[4]
        co=[]
        for i,j in enumerate(scalar):
            diff=vec[j]-mm(b0,powv(y[i],n))
            co.append(div(diff,H[i]))
        if n<=1:assert not any(co)
        if n==2:assert all(v==co[0]for v in co)
        if n==3:
            assert all(v==co[0]+muls(div(y[i]-O,s-O),co[1]-co[0])for i,v in enumerate(co))
        if n in (4,5):
            poly=solve([[powv(t,i)for i in range(3)]for t in y[:3]],co[:3])[0]
            assert all(dot(poly,[powv(t,i)for i in range(3)])==q for t,q in zip(y[:3],co[:3]))
    print('all 63 literal words: exact old/L same profiles through five, global cubic cofactor and actual first cells')
    return G0,y0,w

def fwd():
    repo=Path(os.environ.get("RK_RESEARCH_DIR",str(Path(__file__).resolve().parent.parent)))
    src=repo/"erk11-fourteen-joint-positive-shifts"/"opening.json"
    assert sha256(src.read_bytes()).hexdigest()=="cecfcb9f06d3b9d59cee5b6a57a41e3116fdf649b01489feb5ffd148a3b533f8"
    d=json.loads(src.read_text())
    t=Q(8,3)
    def ev(v):return sum(Q(z)*t**i for i,z in enumerate(v[0]))/sum(Q(z)*t**i for i,z in enumerate(v[1]))
    assert all(ev(v)for v in d["pivots"])
    A=[[ev(v)/t for v in row]for row in d["A"]]
    Pi=[[ev(v)*t**j for v in row]for j,row in enumerate(d["Pi"])]
    assert Pi[0]==[1]+[0]*7
    assert list(map(sum,zip(*Pi)))==[0]*7+[1]
    assert [sum(v/Q(j+1)for j,v in enumerate(col))for col in zip(*Pi)]==A[-1]+[0]
    return [[P(u)for u in row]for row in A],[[P(u)for u in row]for row in Pi]

def splice(R,Y,w):
    c=[O-mm(P(T[0]),y)for y in Y]
    n=len(R)
    for j,jmate in ((2,4),(3,14)):
        for row in R:
            assert div(row[j]if j<len(row)else Z,w[j])==div(row[jmate]if jmate<len(row)else Z,w[jmate])
    A,Pi=fwd()
    Real=[a[:]for a in A]
    B=[Z]*8
    def ev(poly,x):
        v=Z
        for p in reversed(poly):v=mm(v,x)+p
        return v
    def I(poly):return [Z]+[mm(v,ir(j+1))for j,v in enumerate(poly)]
    Pi=list(zip(*Pi))
    for i in range(n-1,-1,-1):
        js=list(range(n-1,i,-1))
        L=[div(muls(P(T[0]),w[j],R[j][i] if i<len(R[j]) else Z),w[i])for j in js]
        h=[ev(I(q),c[i])-dot(L,[ev(q,c[j])for j in js])for q in Pi]
        Real.append(h+L)
        B.append(w[i])
    loc=lambda j:8+n-1-j
    dst={loc(15):0,loc(4):7,loc(2):loc(4),loc(3):loc(14)}
    geom=[sum(x,Z)for x in A]+c[::-1]
    route={}; Out=[];Wt=[];Cs=[]
    for j,row in enumerate(Real):
        assert len(row)==j
        output=[Z]*len(Out)
        for i,v in enumerate(row):output[route[i]]+=v
        if j in dst:
            h=route[j]=route[dst[j]]
            assert output==Out[h]+[Z]*(len(output)-h)
            assert geom[j]==Cs[h]
            Wt[h]+=B[j]
        else:
            route[j]=len(Out)
            Out.append(output); Wt.append(B[j]); Cs.append(geom[j])
    assert len(Out)==20 and list(map(len,Out))==list(range(20))
    assert all(sum(a,Z)==c for a,c in zip(Out,Cs)) and sum(Wt,Z)==O
    assert len({tuple(str(q) for q in a+[Z]*(20-len(a)))for a in Out})==20
    print('four literal physical fusions, strict 24 to 20, all residual row sums and actual column guards')
    return Out,Wt

@lru_cache(None)
def sz(t):return 1+sum(sz(v)for v in t)
@lru_cache(None)
def fac(t):return sz(t)*prod(fac(v)for v in t)
@lru_cache(None)
def graft(t):
    out={tuple(sorted(t+((),)))}
    for i,u in enumerate(t):
        out.update(tuple(sorted(t[:i]+(v,)+t[i+1:]))for v in graft(u))
    return frozenset(out)
def name(t):return "["+"".join(map(name,t))+"]"

def verify(A,b):
    @lru_cache(None)
    def flow(t):
        Phi=vec(t)
        return [dot(a,Phi)for a in A]
    @lru_cache(None)
    def vec(t):
        return [muls(*a)for a in zip(*(flow(u)for u in t))]if t else [O]*20
    @lru_cache(None)
    def scalar(t,i):
        v=O
        for s in t:
            u=sum((mm(a,scalar(s,j))for j,a in enumerate(A[i])if a),Z)
            v=mm(v,u)
        return v
    Tree=[()]
    for n in range(1,10):
        for t in Tree:
            assert dot(b,vec(t))==P(Q(1,fac(t)))
        if n==1:Ns=0
        Ns+=len(Tree)
        Tree=sorted({v for t in Tree for v in graft(t)})
    assert Ns==486 and len(Tree)==719
    pool=[]
    for n in range(1,10):
        def build(start,left,prefix):
            if not left:
                yield tuple(sorted(prefix));return
            for j in range(start,len(pool)):
                u=pool[j];w=sz(u)
                if w>left:break
                yield from build(j,left-w,prefix+(u,))
        tn=sorted(set(build(0,n-1,())))
        for t in tn:
            assert sum((mm(w,scalar(t,i))for i,w in enumerate(b)if w),Z)==P(Q(1,fac(t)))
        pool+=tn
    assert len(pool)==Ns
    for t in Tree:
        ex=dot(b,vec(t))-P(Q(1,fac(t)))
        if ex:
            other=sum((mm(w,scalar(t,i))for i,w in enumerate(b)if w),Z)-P(Q(1,fac(t)))
            assert other==ex
            z=ball(ex)
            assert 0 not in z
            assert AB('-0.01')<z<AB('0.01')
            print('both complete independent literal ordinary-through-nine tree censuses: 486+486')
            print('first order-ten failure',name(t),z.str(22))
            return
    assert False, 'no order-ten failure'

if __name__=='__main__':
    verify(*splice(*prep()))
