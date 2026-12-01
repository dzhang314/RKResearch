"""Exact old words and actual literal stage replay for the movable-horizon ERK12 ingress."""
import ast
from argparse import ArgumentParser
from functools import reduce, lru_cache
from hashlib import sha256
from math import prod
from pathlib import Path
import sympy as S
from flint import fmpq as FQ, fmpq_poly as FP, arb, ctx
ctx.prec=330
Q=S.Rational
r,t=S.symbols("r t")
l=Q(3,5)

def gg(x):return x**5-5*x**4/2+Q(25,11)*x**3-Q(10,11)*x*x+5*x/33-Q(1,132)
def hh(x):return x**4-2*x**3+Q(4,3)*x*x-x/3+Q(1,42)
def Ss(x,r):return x*x*(x-r)**2
def Is(x,r):return x**5/5-r*x**4/2+r*r*x**3/3
eps=S.cancel((r-l)/(hh(l)/gg(l)-hh(r)/gg(r)))
shift=S.cancel(l+eps*hh(l)/gg(l))
mesh=S.cancel(((t-shift)*gg(t)+eps*hh(t))/((t-l)*(t-r)))
gate=S.cancel((gg(l)*(Is(t,r)-Ss(t,r)*(t-l))-gg(t)*Is(l,r))/(t-l))
m=S.Poly(S.fraction(mesh)[0],t).primitive()[1]
f=S.Poly(gate,t).primitive()[1]
subs=S.subresultants(m.as_expr(),f.as_expr(),t)
assert [S.degree(s,t)for s in subs]==[4,4,3,2,1,0]
P=S.Poly(subs[-1],r).clear_denoms()[1].primitive()[1].monic()
assert P.degree()==24 and P.is_irreducible
assert sha256((",".join(map(str,P.all_coeffs()))+"\n").encode()).hexdigest()=="2d0bffbc147be0524f345b94cb00803e9a8f06763865704cbde9c3edbc432a91"
a0,b0=Q(2684114843,10**10),Q(2684114844,10**10)
assert P.count_roots(a0,b0)==1 and P.eval(a0)*P.eval(b0)<0
ra,rb=P.refine_root(a0,b0,eps=Q(1,10**75))
assert P.eval(ra)*P.eval(rb)<0
sub1,sub0=S.Poly(subs[-2],t).all_coeffs()

mod=FP([FQ(str(c))for c in reversed(P.all_coeffs())])
class K:
    __slots__=("a",)
    field=True
    def __init__(self,q=0):
        if isinstance(q,K):self.a=q.a
        elif isinstance(q,FP):self.a=q%mod
        else:self.a=FP([FQ(int(q) if isinstance(q,bool) else str(q))])
    def __bool__(self):return not self.a.is_zero()
    def __eq__(a,b):return a.a==K(b).a
    def __neg__(a):return K(-a.a)
    def __add__(a,b):return K(a.a+K(b).a)
    __radd__=__add__
    def __sub__(a,b):return a+-K(b)
    def __rsub__(a,b):return K(b)+-a
    def __mul__(a,b):return K(a.a*K(b).a)
    __rmul__=__mul__
    def inv(a):
        assert a
        g,s,_=a.a.xgcd(mod)
        assert g.degree()==0
        return K(s/g[0])
    def __truediv__(a,b):return a*K(b).inv()
    def __rtruediv__(a,b):return K(b)*a.inv()
    def __pow__(a,n):
        if n<0:return a.inv()**(-n)
        if n==0:return K(1)
        h=a**(n//2)
        return h*h*a if n&1 else h*h
Z,O=K(0),K(1)
rk=K(FP([0,1]));lk=K(l)
def polyval(co,x,z):
    for a in reversed(co):z=z*x+a
    return z
def lift(expr):
    n,d=S.fraction(S.cancel(expr))
    p=lambda s:K(FP([FQ(str(c))for c in reversed(S.Poly(s,r).all_coeffs())]))
    return p(n)/p(d)
tk=-lift(sub0)/lift(sub1)
meshco=[lift(c)for c in reversed(S.Poly(mesh,t).all_coeffs())]
gateco=[lift(c)for c in reversed(S.Poly(gate,t).all_coeffs())]
assert polyval(meshco,tk,Z)==0 and polyval(gateco,tk,Z)==0
assert gg(lk)*(Is(tk,rk)-Ss(tk,rk)*(tk-lk))==gg(tk)*Is(lk,rk)
assert gg(lk) and gg(rk) and gg(tk) and lift(eps) and tk-rk/2
print("Exact P24 field, guarded simple real root, literal t and genuine second primitive equality")

cli=ArgumentParser()
cli.add_argument("--old",type=Path,default=Path(__file__).resolve().parents[1]/"erk12-twenty-one-real/build21.py")
arg=cli.parse_args()
assert sha256(arg.old.read_bytes()).hexdigest()=="2eb3699ea6712e2598054564db7e6994ea4d4c4b9d00030cb961be88a83e2b79"
source=ast.parse(arg.old.read_text())
need={"vec0","pad","e","add","mul","nd","ev","I","ell","s","sol","solve","powrow","coords","cardinal","reverse","dt"}
cells=[u for u in source.body if isinstance(u,ast.FunctionDef) and u.name in need]
assert {u.name for u in cells}==need
exec(compile(ast.Module(body=cells,type_ignores=[]),str(arg.old),"exec"),globals(),globals())
L0,D0=reverse(tk/rk,O/rk,lk/rk)
L=[[v*rk for v in row]for row in L0]
DR=[[v/rk**j for v in row]for j,row in enumerate(D0)]
CY=[Z,tk,O,rk,rk,lk]
assert coords(L)==CY
assert [ev(p,Z)for p in zip(*DR)]==e(0,6)
assert [ev(p,rk)for p in zip(*DR)]==e(4,6)
assert [ev(p,O)for p in zip(*DR)]!=e(2,6)

# An independent full true-word pass on the literal, scaled 6 x 6 data.
oldS=nd((Z,Z,rk,rk))
oldT=nd((Z,rk,rk/2,lk))
def exact_rank(M):
    mat=[list(row)for row in M]
    n=0
    for j in range(len(mat[0])):
        i=next((i for i in range(n,len(mat))if mat[i][j]),None)
        if i is None:continue
        mat[i],mat[n]=mat[n],mat[i]
        for k in range(n+1,len(mat)):
            c=mat[k][j]/mat[n][j]
            if c: mat[k]=[x-c*y for x,y in zip(mat[k],mat[n])]
        n+=1
    return n
words=[([O]*6,[O])]
V=[]; U=[]
for k in range(5):
    if k<=3:
        for values,nom in words:
            assert [dt(a,values)for a in DR]==pad(nom,4)
    else:
        for values,nom in words:
            p4=add(nom,pad([dt(a,values)for a in DR],5),-O)
            assert ev(p4,Z)==0 and ev(p4,rk)==0
            V.append(p4)
            pp=add([Z]+nom,pad([dt(a,[x*y for x,y in zip(CY,values)])for a in DR],6),-O)
            assert ev(pp,Z)==ev(pp,rk)==0
            U.append(pp)
            prim=add(I(nom),pad([dt(a,[dt(w,values)for w in L])for a in DR],6),-O)
            assert ev(prim,rk)==ev(I(p4),rk)
    words=[pair for v,u in words for pair in (([dt(row,v)for row in L],I(u)),
                                         ([a*b for a,b in zip(CY,v)],[Z]+u))]
assert len(V)==16 and exact_rank(V)==2 and exact_rank(V+[oldS,oldT])==2
assert exact_rank([pad(p,6)for p in V]+U)==4 and any(ev(p,O)for p in V)
print("Literal old six rows: all 15 cubic-and-lower and all 16 fourth words; exact V2, U4, true r, not cubic literal one")

# Independently bracket all roots and scalar liveness for the exact selected real embedding.
realr=arb((FQ(str(ra))+FQ(str(rb)))/2,(FQ(str(rb))-FQ(str(ra)))/2)
assert realr.contains(FQ(str(ra))) and realr.contains(FQ(str(rb)))
az=arb(0);ao=arb(1)
def toA(v):
    v=K(v)
    return polyval([arb(c)for c in v.a.coeffs()],realr,az)
def gi(x):return x**5-arb("5/2")*x**4+arb("25/11")*x**3-arb("10/11")*x*x+arb("5/33")*x-arb("1/132")
rt=toA(tk);rl=arb("3/5")
centers=["0.513206441756764806447565484828314571410378166505332",
         "0.726595751405739103619006710765613868336384594367600",
         "0.91388022848670086294171586792909442296"]
# These decimal strings are rational bracket inputs; equality of the roots is not inferred from them.
dlt=FQ(1,10**35)
mc=[toA(a)for a in meshco]
other=[]
for a in centers:
    m0=FQ(str(Q(a)))
    a0,b0=m0-dlt,m0+dlt
    fa,fb=polyval(mc,arb(a0),az),polyval(mc,arb(b0),az)
    assert fa*fb<0
    v=arb(m0,dlt)
    assert v.contains(a0) and v.contains(b0)
    other.append(v)
ys=[rl,rt,*other,realr,az,ao]
assert all(0<y<1 for y in ys[:6])
assert all(not gi(y).contains(0) for y in ys[:6])
assert all(abs(a-b)>arb("0.08")for i,a in enumerate(ys)for b in ys[i+1:])
def dot(p,q):return sum((a*b for a,b in zip(p,q)),az)
def addA(p,q,k=ao):return [a+k*b for a,b in zip(p,q,strict=True)]
def mulA(p,q):
    v=[az]*(len(p)+len(q)-1)
    for i,a in enumerate(p):
        for j,b in enumerate(q):v[i+j]=v[i+j]+a*b
    return v
def nodA(xs):
    p=[ao]
    for a in xs:p=mulA(p,[-a,ao])
    return p
def IA(p,x):return sum((a*x**(i+1)/(i+1)for i,a in enumerate(p)),az)
def evalA(p,x):return polyval(p,x,az)
ww=[]
for j,y in enumerate(ys):
    p=nodA(ys[:j]+ys[j+1:])
    ww.append(IA(p,ao)/evalA(p,y))
assert all(abs(w)>arb("0.023")for w in ww) and sum(w<0 for w in ww)==1
assert all((sum((w*y**k for y,w in zip(ys,ww)),az)-ao/(k+1)).contains(0) for k in range(12))
S0=lambda y:y*y*(y-realr)*(y-realr)
IS0=lambda y:y**5/5-realr*y**4/2+realr*realr*y**3/3
V1=lambda y:S0(y)+2*y*(y-realr)*(2*y-realr)*(y-rl)
IV1=lambda y:S0(y)*(y-rl)
D=S0(rl)*(V1(rt)-S0(rt))
assert abs(D)>arb("0.00006")
testG=IV1(rt)/S0(rl)
assert (testG*S0(rl)-IS0(rt)+gi(rt)*IS0(rl)/gi(rl)).contains(0)
U1=sum((w*(ao-y)*gi(ao-y)for y,w in zip(ys[:6],ww[:6])),az)
kk=ww[5]*(gi(realr)-IS0(realr)*gi(rl)/IS0(rl))/U1
Delta=arb("1/132")-kk*(1-realr)*gi(realr)
assert abs(Delta)>arb("0.007")
print("Outward: all scalar sites split and separated > .08, all mass magnitudes > .023 (one negative), actual early eval det > .00006, r-last pivot > .007")

# Stronger scoped bound on this one mesh: regardless of forward contact,
# no r-last continuation of any of its six chronological late choices works.
from itertools import permutations
s0=1-realr
late=[]
for pp,qq in permutations([1-y for y in other],2):
    h=nodA([az,ao,pp,s0]); hs=(h,[az]+h)
    rat=lambda p,u:IA(p,u)/(u*gi(u))
    xi=lambda p:(IA(p,ao)+kk*IA(p,s0))/Delta
    a,b=[rat(p,pp)-xi(p)for p in hs]
    c,d=[rat(p,qq)-rat(p,pp)for p in hs]
    late.append(a*d-b*c)
assert len(late)==6 and all(abs(w)>arb(118) for w in late)
print("Original r-last necessary determinant, all six ordered late choices: abs > 118 on this exact mesh")

# Produce a genuine chronology with all free late donor columns set to zero.
GA=[[az]*6 for _ in range(6)]
GA[1][0]=testG
for i,y in enumerate(ys[2:6],2):
    p=IS0(y)-gi(y)*IS0(rl)/gi(rl)
    q=IV1(y)
    u=(q-p)/(V1(rt)-S0(rt))
    v=(p-u*S0(rt))/S0(rl)
    GA[i][0],GA[i][1]=v,u
    assert (v*S0(rl)+u*S0(rt)-p).contains(0)
    assert (v*S0(rl)+u*V1(rt)-q).contains(0)

# Forward face: independently read the earlier rational dirty-zero literal.
data=["","1/2","13/11 -13/11","-1/13 3/2 -11/26","37/156 2/3 -11/156 1/6",
      "76687/50625 18278/10125 -5291/1875 -212602/50625 275132/50625",
      "8021/16875 140608/374625 -12298/50625 -17576/16875 96668/50625 143/555",
      "113/507 64/111 -22/507 8/33 4/11 -16875/756613 13500/20449"]
F0r=[[Q(a)/2 for a in z.split()]for z in data]
F0=S.Matrix([row+[0]*(8-len(row))for row in F0r])
C0=F0*S.ones(8,1)
d0=F0*C0-C0.applyfunc(lambda v:v*v/2)
DF=S.Matrix([[u**j for j in range(5)]+[v*u**j for j in range(3)]for u,v in zip(C0,d0)]).inv()[:5,:]
assert S.Matrix([[Q(1,j+1)for j in range(5)]])*DF==F0[-1,:]
AX=[[arb(FQ(str(u)))for u in row]for row in F0r]
Dd=[[arb(FQ(str(DF[i,j])))for j in range(8)]for i in range(5)]
RD=[[toA(v)for v in row]for row in DR]
LO=[[toA(v)for v in row]for row in L]
match=[6,1,7,5,5,0]  # actual old clocks (0,t,1,r,r,l) in scalar chronological list
m0=arb("1/10000")
rw=[m0]*6+[-m0]*6+ww
R=LO+[row+[az]*6 for row in LO]
for i,y in enumerate(ys):
    row=[IA(p,y)for p in zip(*RD)]+[az]*(6+i)
    if i<6:
        for j in range(i):
            if j>1:continue
            k=GA[i][j]
            a=[-evalA(p,ys[j])for p in zip(*RD)]+[az]*(6+i)
            a[12+j]=ao
            for n,h0 in enumerate(match):
                if h0==j:a[n]=a[n]+m0/ww[j];a[n+6]=a[n+6]-m0/ww[j]
            row=addA(row,a,k)
    R.append(row)
assert len(R)==20
assert all((sum(row,az)-y).contains(0) for row,y in zip(R,[toA(v)for v in CY]*2+ys))
R0=[row+[az]*(20-len(row))for row in R]
assert all(a.is_finite() for row in R0 for a in row)
for j,i in enumerate(match):
    assert all((a[j+6]/rw[j+6]-a[12+i]/rw[12+i]).contains(0)for a in R0)
# Independent literal width-20 fold map. Equal-row proofs use exact algebra in README.
primal_c=[1-y for y in [toA(v)for v in CY]*2+ys]
raw=AX[:]; weight=[az]*8
for j in range(19,-1,-1):
    Tj=[R0[i][j]*rw[i]/rw[j]for i in range(19,j,-1)]
    p=[IA(f,primal_c[j])for f in zip(*Dd)]
    for k,a in zip(range(19,j,-1),Tj):
        p=addA(p,[evalA(f,primal_c[k])for f in zip(*Dd)],-a)
    raw.append(p+Tj)
    weight.append(rw[j])
fold={8:0,9:7,**{21-j:15-i for j,i in enumerate(match)}}
physical=[];b=[];who=[]
for i,row in enumerate(raw):
    v=[az]*len(physical)
    for j,x in enumerate(row):v[who[j]]=v[who[j]]+x
    if i in fold:
        j=who[fold[i]]
        assert all((x-y).contains(0)for x,y in zip(v,physical[j]+[az]*(len(v)-len(physical[j]))))
        b[j]=b[j]+weight[i];who.append(j)
    else:
        who.append(len(physical));physical.append(v);b.append(weight[i])
assert len(physical)==20 and [len(row)for row in physical]==list(range(20))
assert all(a.is_finite() for row in physical for a in row)
assert sum(x<0 for x in b)==1
assert all(x.is_zero() or abs(x)>arb("0.00009") for x in b)
print("Literal 28→20 strict rows with six exact matched old columns and two exact endpoint folds; all postfold active weights guarded")

# A different leaf-graft evaluator. Enclosures corroborate through-11 equality,
# which is proved by the exact source identities, and certify a true grade-12 failure.
@lru_cache(None)
def graft(t):
    return frozenset([tuple(sorted((*t,())))]+
        [tuple(sorted((*t[:j],v,*t[j+1:])))for j,u in enumerate(t)for v in graft(u)])
@lru_cache(None)
def size(t):return 1+sum(map(size,t))
@lru_cache(None)
def fac(t):return size(t)*prod(map(fac,t))
@lru_cache(None)
def phi(t):
    a=[ao]*20
    for u in t:a=[x*y for x,y in zip(a,Ap(u))]
    return a
@lru_cache(None)
def Ap(t):
    a=phi(t)
    return [dot(row,a)for row in physical]
# A separate exact rational check of every original low forward derivative.
@lru_cache(None)
def phiF(t):
    p=S.ones(8,1)
    for u in t:p=p.multiply_elementwise(F0*phiF(u))
    return p
Ts={()};fc=0
for k in range(1,6):
    for tree in Ts:
        assert DF*phiF(tree)==S.Matrix([Q(k,fac(tree))*int(j==k-1)for j in range(5)])
        fc+=1
    Ts={u for t in Ts for u in graft(t)}
assert fc==17
trees={()}; n=0
for k in range(1,12):
    for tree in trees:
        w=dot(b,phi(tree))-ao/fac(tree)
        assert w.contains(0) and abs(w)<arb("1e-22"),(k,tree,w)
    n+=len(trees)
    trees={u for t in trees for u in graft(t)}
assert n==3047 and len(trees)==4766
for tree in sorted(trees):
    w=dot(b,phi(tree))-ao/fac(tree)
    if not w.contains(0):
        assert abs(w)>arb("1e-14")
        print("Real exact order 11 by proof; 3047 independent interval reads; true order12 failing tree",tree,"gamma",fac(tree),"residual",w)
        break
else:raise AssertionError("no independently separated exact order12 failure")
