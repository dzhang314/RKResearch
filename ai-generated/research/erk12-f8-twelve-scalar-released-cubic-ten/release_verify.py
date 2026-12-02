"""Outward literal verification for the algebraically paid true quartic stage map."""
from release_core import *
from flint import arb,ctx
from itertools import product,combinations
from pathlib import Path
from fractions import Fraction
from functools import lru_cache
from hashlib import sha256
import json,os
ctx.prec=850
zz,oo=arb(0),arb(1)

def aa(q):
    if isinstance(q,arb):return q
    if isinstance(q,Q):return arb(q)
    q=Fraction(q);return arb(Q(q.numerator,q.denominator))

def iv(lo,hi):return arb(aa((lo+hi)/2),aa((hi-lo)/2))
def ev(poly,x):
    v=zz
    for a in reversed(poly.coeffs() if isinstance(poly,P) else poly):
        v=v*x+aa(a)
    return v
def chk(x,cut="1e-87"):
    assert 0 in x and abs(x)<aa(cut),x
def dot0(a,b):
    return sum((u*v for u,v in zip(a,b)),zz)
def intg(f):return sum((v/(j+1)for j,v in enumerate(f)),zz)
def poly0(ys):
    p=[oo]
    for x in ys:
        p=[-x*p[0]]+[u-x*v for u,v in zip(p,p[1:])]+[p[-1]]
    return p

def verify_mesh():
    src=json.loads((Path(__file__).resolve().parent/"release_centers.json").read_text())
    co=data()
    p=co['pQuin'];an=src['a'];ad=10**src['a_digits']
    lo,hi=Q(an,ad),Q(an+1,ad)
    assert p(lo)*p(hi)<0
    a=iv(lo,hi)
    assert 0 not in ev(p.derivative(),a) and p.degree()==5
    wp=[ev(q,a)for q in co['W_polys']]
    assert 0 not in wp[-1]
    for j in range(6):
        chk(sum((wp[i]*aa(Q(1,i+j+3)-Q(1,i+j+2))for i in range(5)),zz)-a**j*aa(co['mu'][j]))
    tail=[]
    den=10**src['tail_digits']
    for m in src['late']:
        l,h=Q(m,den),Q(m+1,den)
        assert ev(wp,aa(l))*ev(wp,aa(h))<0
        q=iv(l,h)
        assert 0 not in ev([i*wp[i]for i in range(1,5)],q)
        tail.append(q)
    T=[a*aa(v)for v in co['y']]+tail
    Y=[*map(aa,co['y']),*(x/a for x in tail)]
    Mesh=[zz,oo,*T]
    gg=[intg(poly0([v for j,v in enumerate(Mesh)if j!=i]))for i in range(len(Mesh))]
    lam=[g/prod(x-y for i,y in enumerate(Mesh)if j!=i)for j,(g,x)in enumerate(zip(gg,Mesh))]
    RT=[gg[2]/g for g in gg[2:]]
    assert min(abs(a-b)for a,b in combinations(Mesh,2))>aa('.013')
    assert min(map(abs,lam))>aa('.004')
    assert max(map(abs,lam))<aa('1.5')
    assert all(0<q<1 for q in T)
    for ar,q in zip(RT,co['gamma']):chk(ar-1/aa(q))
    for j in range(12):chk(sum((w*y**j for w,y in zip(lam,Mesh)),zz)-oo/(j+1))
    print('exact scale quintic + four disjoint true quartic roots; physical gap>.013, .004<|mass|<1.5')
    return co,a,Mesh,Y,lam,RT

def reverse(co,a,T,Y,lam,R):
    # Exact rational basis inverse, with real algebraic values only in the late targets.
    V=sdata(co['y'],[1/x for x in co['gamma']])
    Vi=list(map(list,zip(*[gauss(V,[Q(i==j)for j in range(6)])for i in range(6)])))
    taps=[list(map(aa,row))for row in co['G']]
    cells=[*co['BB']]
    def target(y,r):
        return [y**(j+1)/(j+1)+r*ev(cells[j-1],y)for j in (1,2,3)]+[r*ev(cells[j],y)for j in (3,4,5)]
    for i in range(6,10):
        taps.append(mat_vec([list(map(aa,row))for row in Vi],target(Y[i],R[i]),zz)+[zz]*(i-6))
    G=[[],[oo],[],[oo],[]]
    for i,row in enumerate(taps[1:],start=1):
        G.append([Y[i]-sum(row,zz),row[0],zz,zz,zz,*row[1:]])
    G+=[[oo]+[zz]*13,[oo/a]+[zz]*14]
    PhY=[zz,oo,zz,oo,zz,*Y[1:],oo,oo/a]
    L=[oo,oo,-oo,-oo,lam[0],*lam[3:],lam[2],lam[1]]
    assert len(G)==len(L)==16
    for i,row in enumerate(G):
        assert len(row)<=i
        chk(sum(row,zz)-PhY[i])
        assert all(j>=len(row) or row[j].is_zero()for j in (2,3,4,14,15))
    # Independent actual raw word recursion vs exact polynomial cofactor recursion.
    V0={"":([oo]*16,O,P())}
    for n in range(1,5):
        for Ls in product("LY",repeat=n):
            word=''.join(Ls);p,r,I=V0[word[1:]]
            if word[0]=='Y':
                V0[word]=([q*x for q,x in zip(p,PhY)],r,I*P([0,1]))
            else:
                B=I.coeffs()
                F=sum((q*cells[j+3]for j,q in enumerate(B)),P())
                if n>1:F+=r*cells[n-2]
                V0[word]=([dot0(row,p)for row in G],r/n,F)
            out,r,I=V0[word]
            assert I.degree()<=n-1
            for i,j in enumerate([1,*range(5,14)]):
                chk(out[j]-aa(r)*Y[i]**n-R[i]*ev(I,Y[i]))
            chk(out[1]-out[3]);chk(out[1]-out[14])
    n4=sum(len(Ls)==4 for Ls in V0)
    assert (len(V0),n4)==(31,16)
    print('actual extra cubic generator, six exact local frames; all 30 genuine nonconstant words through four')
    return G,PhY,L

def splice(a,R,Y,L):
    repo=Path(os.environ.get('RK_RESEARCH_DIR',str(Path(__file__).resolve().parent.parent)))
    src=repo/"erk11-fourteen-joint-positive-shifts"/"opening.json"
    assert sha256(src.read_bytes()).hexdigest()=="cecfcb9f06d3b9d59cee5b6a57a41e3116fdf649b01489feb5ffd148a3b533f8"
    d=json.loads(src.read_text()); th=Q(8,3)
    def r(z):
        n,den=z
        def e(x):return sum((Q(v)*th**i for i,v in enumerate(x)),Z)
        return e(n)/e(den)
    assert all(r(v)for v in d["pivots"])
    A=[[r(q)/th for q in row]for row in d["A"]]
    DF=[[r(q)*th**j for q in row]for j,row in enumerate(d["Pi"])]
    assert DF[0]==[1]+[0]*7
    assert list(map(sum,zip(*DF)))==[0]*7+[1]
    assert [sum(v/Q(j+1)for j,v in enumerate(col))for col in zip(*DF)]==A[-1]+[0]
    C=[oo-a*y for y in Y];n=16
    B=[zz]*8
    G=[list(map(aa,row))for row in A]
    for i in range(n-1,-1,-1):
        js=list(range(n-1,i,-1))
        row=[a*L[j]*(R[j][i] if i<len(R[j]) else zz)/L[i] for j in js]
        FF=[ev([Z]+[v/(k+1)for k,v in enumerate(q)],C[i])-
            dot0(row,[ev(q,C[j])for j in js])for q in zip(*DF)]
        G.append(FF+row);B.append(L[i])
    ids=lambda i:8+n-1-i
    folds={ids(15):0,ids(4):7,ids(2):ids(4),ids(3):ids(14)}
    clock=[aa(sum(r))for r in A]+C[::-1]
    out=[];bw=[];cc=[];slots={}
    for i,r0 in enumerate(G):
        assert len(r0)==i
        row=[zz]*len(out)
        for j,x in enumerate(r0):row[slots[j]]+=x
        if i in folds:
            t=slots[i]=slots[folds[i]]
            for p,q in zip(row,out[t]+[zz]*(len(row)-t)):chk(p-q)
            chk(clock[i]-cc[t])
            bw[t]+=B[i]
        else:
            slots[i]=len(out);out.append(row);bw.append(B[i]);cc.append(clock[i])
    assert list(map(len,out))==list(range(20))
    for x,y in zip(out,cc):chk(sum(x,zz)-y)
    chk(sum(bw,zz)-oo)
    padded=[a+[zz]*(20-len(a))for a in out]
    assert all(any(0 not in x-y for x,y in zip(a,b))for a,b in combinations(padded,2))
    print('four exact normalized-column/endpoint fusions; 20 separate literal strict rows')
    return out,bw

@lru_cache(None)
def size(t):return 1+sum(size(v)for v in t)
@lru_cache(None)
def fact(t):return size(t)*prod(fact(v)for v in t)
@lru_cache(None)
def add(t):
    out={tuple(sorted(t+((),)))}
    for i,s in enumerate(t):
        out.update(tuple(sorted(t[:i]+(v,)+t[i+1:]))for v in add(s))
    return frozenset(out)
def name(t):return "["+"".join(map(name,t))+"]"
def tree_verify(A,b):
    @lru_cache(None)
    def vec(t):return [prod(x)for x in zip(*(flow(v)for v in t))]if t else [oo]*20
    @lru_cache(None)
    def flow(t):return [dot0(r,vec(t))for r in A]
    @lru_cache(None)
    def scal(t,i):
        return prod(sum((x*scal(v,j)for j,x in enumerate(A[i])if not x.is_zero()),zz)for v in t)
    T=[()];C=0
    for n in range(1,11):
        for t in T:chk(dot0(b,vec(t))-oo/fact(t))
        C+=len(T)
        T=sorted({r for t in T for r in add(t)})
    assert C==1205 and len(T)==1842
    pool=[]
    for n in range(1,11):
        def build(s,rest,word):
            if not rest:
                yield tuple(sorted(word));return
            for j in range(s,len(pool)):
                t=pool[j];a=size(t)
                if a>rest:break
                yield from build(j,rest-a,word+(t,))
        nt=sorted(set(build(0,n-1,())))
        for t in nt:chk(sum((w*scal(t,i)for i,w in enumerate(b)if not w.is_zero()),zz)-oo/fact(t))
        pool+=nt
    assert len(pool)==1205
    for t in T:
        v=dot0(b,vec(t))-oo/fact(t)
        if 0 not in v:
            w=sum((x*scal(t,i)for i,x in enumerate(b)if not x.is_zero()),zz)-oo/fact(t)
            chk(w-v);assert 0 not in w
            print('two complete independent outward ordinary-through-ten censuses: 1205+1205')
            print('literal order-eleven failure',name(t),v.str(23))
            return
    assert False
if __name__=='__main__':
    C,a,T,Y,w,F=verify_mesh()
    tree_verify(*splice(a,*reverse(C,a,T,Y,w,F)))
