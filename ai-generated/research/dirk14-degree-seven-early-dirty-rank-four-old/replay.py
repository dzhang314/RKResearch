"""Four real dirty-root locations; one literal old rank-four causal witness."""
from contextlib import redirect_stdout
from functools import cache
from io import StringIO
from itertools import combinations_with_replacement, product
from math import comb, prod
from pathlib import Path
from runpy import run_path

from sympy import CRootOf, Matrix, Poly, QQ, Rational as Q, symbols
from sympy.polys.matrices import DomainMatrix

root=Path(__file__).resolve().parent.parent
with redirect_stdout(StringIO()):
    base=run_path(str(root/"dirk14-degree-seven-five-copy-dirty-old-bank/replay.py"))
s,z,TS,RS=map(base.get,("s","z","TS","RS"))
r=Q(17,100)
oldc=base["cn"][:8]
oldh=base["hn"][:8]
A8=Matrix(base["raw"][:8])[:,:8]
A8low=Matrix([[c**j for j in range(6)]+[h*c**j for j in range(3)]
              for c,h in zip(oldc,oldh)])
assert A8low.rank()==8
d1=Matrix([c**3*h for c,h in zip(oldc,oldh)])
d2=Matrix([h*h for h in oldh])
pure6=Matrix([x**6 for x in oldc])
G=Matrix.hstack(A8*d1,A8*d2,A8*pure6-Matrix([x**7/7 for x in oldc]))
assert G[[5,7],:2].det()!=0
line=G[[5,7],:].nullspace()
assert len(line)==1 and line[0][2]!=0
la,lb,g=list(line[0]/line[0][2])
assert (la,lb,g)==(Q(-65012853,17178875),Q(-92424402,12270625),Q(1))
combination=Matrix([la,lb,g])
u=G*combination
assert all(u[i]==0 for i in (0,5,7))
dc=base["dirty"]
shape=[z*s**j for j in range(4)]+[z*z]
W=sum(a*b for a,b in zip(Matrix([base["nuisance"](oldc[i],oldh[i],7) for i in dc]).inv()*u[dc,:],shape))
v8=la*d1+lb*d2+pure6
gamma,free=A8low.gauss_jordan_solve(v8)
gamma=gamma.subs({t:0 for t in free})
null=A8low.nullspace()[0]
inps=[s**j for j in range(6)]+[z*s**j for j in range(3)]
vin=lambda v:sum(a*b for a,b in zip(v,inps))
aout=lambda v:sum(a*b for a,b in zip(v,TS+RS))
zclock=Q(-1,2)
assert zclock not in oldc
actual_v=la*z*s**3+lb*z*z+s**6
den=vin(null)
P=Poly(((aout(gamma)-W-s**7/7)*den+(actual_v-vin(gamma))*aout(null)).subs(s,zclock),z).monic()
assert P.degree()==4 and P.is_irreducible
assert P.as_expr() == z**4-Q(1074987389499,1223333949040)*z**3-Q(13314453811919641,104991412842408960)*z**2-Q(65509834167826327,17638557357524705280)*z+Q(7767344078056369,338660301264474341376)
assert P.gcd(Poly(den.subs(s,zclock),z)).degree()==0
iso=P.intervals(eps=Q(1,10**12))
assert len(iso)==4 and all(p==1 for _,p in iso)
assert Q(".0052")<iso[2][0][0]<iso[2][0][1]<Q(".0053")
print("Exact simple positive dirty height in (.0052,.0053) of the original quartic; all four real roots and the feature pivot separated.")

sqrtroot=CRootOf(P.as_expr(),2)
K=QQ.algebraic_field(sqrtroot)
O,I=K.zero,K.one
put=lambda c:K.from_sympy(Q(c))
h9=K.from_sympy(sqrtroot)
assert h9!=O
cz=put(zclock)
def ev_model(f,x,h):
    return sum((put(a)*x**i*h**j for (i,j),a in Poly(f,s,z).terms()),O)
def dot(a,b):
    return sum((x*y for x,y in zip(a,b)),O)
def mat(m):
    return DomainMatrix(m,(len(m),len(m[0])),K)
def tr(m):
    return list(map(list,zip(*m)))
def solve(m,b):
    return [v[0] for v in mat(m).inv().matmul(mat([[a] for a in b])).to_list()]
def low(x,h):
    return [x**j for j in range(6)]+[h*x**j for j in range(3)]
def full(x,h):
    return [x**j for j in range(8)]+[h*x**j for j in range(3)]
aa,bb=map(put,(la,lb))
mark=lambda x,h:aa*h*x**3+bb*h*h+x**6
a=put(Q(4,5))
cn=list(map(put,oldc))+[cz,put(Q(2,5)),put(Q(3,5))]
hn=list(map(put,oldh))+[h9,O,O]
assert len(set(cn))==11-1  # inherited dirty and quiet pair at normalized clock 1
lo=[low(x,h) for x,h in zip(cn,hn)]
VV=[mark(c,h) for c,h in zip(cn,hn)]
assert mat(lo[:9]).det()!=O
coef=solve(lo[:9],VV[:9])
A=[[put(v) for v in row]+[O]*3 for row in A8.tolist()]
a9=solve(tr(lo[:9]),[ev_model(v,cz,h9) for v in TS+RS])
assert dot(a9,VV[:9])-cz**7/7==ev_model(W,cz,h9)
A.append(a9+[O,O])
for j in (9,10):
    x=cn[j]
    assert x**6-dot(lo[j],coef)!=O
    inds=list(range(9))+[j]
    w=solve(tr([lo[i]+[VV[i]] for i in inds]),[x**(k+1)/(k+1) for k in range(6)]+[O,O,O,x**7/7])
    L=[O]*11
    for i,c in zip(inds,w):
        L[i]=c
    A.append(L)
assert all(A[i][j]==O for i in range(11) for j in range(i+1,11))
C=[a*c for c in cn]
H=[a**3*h for h in hn]
A=[[a*v for v in row] for row in A]
D=mat([full(c,h) for c,h in zip(C,H)]).inv().to_list()[:8]
col=lambda n:[c**n for c in C]
read=lambda v:[dot(u,v) for u in A]
dec=lambda v:[dot(u,v) for u in D]
assert read(col(0))==C
assert [u-c**3/3 for u,c in zip(read(col(2)),C)]==H
quiet=[0,5,7,9,10]
assert [i for i,h in enumerate(H) if h==O]==quiet
assert all([dot([C[i]**k for k in range(8)],v) for v in tr(D)]==
           [I if j==i else O for j in range(11)] for i in quiet)
assert mat([low(c,h)+[mark(c,h)] for c,h in zip(C,H)]).rank()==10
print("Literal reordered 11-old matrix: dirty ninth and distinct actual fourth/fifth quiet high pivots live, full degree-seven decoder invertible.")

@cache
def parts(n,k=1):
    return [()] if not n else [(j,*a) for j in range(k,n+1) for a in parts(n-j,j)]
levels=[[]]
reads=[]
fm=[]
gam=[]
F6,F7=[],[]
for n in range(1,8):
    levels.append([])
    for p in parts(n-1):
        for tt in product(*[combinations_with_replacement(levels[k],p.count(k)) for k in sorted(set(p))]):
            tags=[j for u in tt for j in u]
            g=n*prod(gam[j] for j in tags)
            v=[prod((reads[j][i] for j in tags),start=I) for i in range(11)]
            model=Poly(prod((fm[j] for j in tags)),s,z)
            assert all((j==0 and i==n-1 and t==Q(n,g)) or (j==1 and i<=n-4) or (j==2 and i==0 and n==7)
                       for (i,j),t in model.terms())
            assert v==[a**(n-1)*ev_model(model.as_expr(),c,h) for c,h in zip(cn,hn)]
            df=[v[i]-n*C[i]**(n-1)/g for i in range(11)]
            assert all(df[i]==O for i in quiet)
            if n<=6:
                assert dec(df)==[O]*8
                F6.append(df)
            F7.append(df)
            levels[n].append(len(gam))
            gam.append(g)
            reads.append(read(v))
            fm.append(base["act"](model.as_expr()) if n<=6 else None)
assert len(gam)==85
assert mat(F6).rank()==3 and mat(F7).rank()==5
ex1=[c**3*h for c,h in zip(C,H)]
ex2=[h*h for h in H]
rho=[v-c**7/7 for v,c in zip(read(col(6)),C)]
g1,g2=read(ex1),read(ex2)
vhigh=[aa*x+bb*y+t for x,y,t in zip(ex1,ex2,col(6))]
lock=[aa*x+bb*y+t for x,y,t in zip(g1,g2,rho)]
assert lock==[a**7*ev_model(W,c,h) for c,h in zip(cn,hn)]
assert mat(F7+[lock]).rank()==5
assert mat(F7+[g1,g2]).rank()==mat(F7+[g1,g2,rho]).rank()==7
f6,f7=dec(vhigh)[6:]
assert f6!=O or f7!=O
axis=[f7*p-f6*q for p,q in zip(D[6],D[7])]
assert axis!=[O]*11 and dot(axis,vhigh)==O
assert all(dot(axis,v)==O for v in tr([low(c,h) for c,h in zip(C,H)]))
print("All 85 original old profiles: F6/F7=3/5; true causal density rank exactly four. A genuine remaining last-quiet high direction preserves it.")

def reflected(v):
    pp=dec(v)
    return [sum((pp[j]*comb(j,i)*((-1)**i) for j in range(i,8)),O) for i in range(8)]
E=[reflected(ex1),reflected(ex2)]
def mul(p,q):
    c=[O]*(len(p)+len(q)-1)
    for i,a in enumerate(p):
        for j,b in enumerate(q):
            c[i+j]+=a*b
    return c
def trim(p):
    p=list(p)
    while p and p[-1]==O:
        p.pop()
    return p
B=[I]
for i in quiet:
    B=mul(B,[C[i]-I,I])
def qr(p,q):
    p=trim(p)
    r=[O]*max(0,len(p)-len(q)+1)
    while len(p)>=len(q):
        u=p.pop()/q[-1]
        k=len(p)-len(q)+1
        r[k]=u
        for j in range(len(q)-1):
            p[j+k]-=u*q[j]
        p=trim(p)
    return trim(r),p
G=[]
for e in E:
    q,r0=qr(e,B)
    assert not r0
    G.append(q)
g,h=G
while h:
    g,h=h,qr(g,h)[1]
assert len(g)==1 and (E[0][7]!=O or E[1][7]!=O)
print("Actual E is two-dimensional with true top degree seven and no common sixth polynomial root; no origin or late scalar match asserted.")
