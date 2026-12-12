from pathlib import Path
from hashlib import sha256
from contextlib import redirect_stdout
from io import StringIO
from itertools import combinations

base=Path(__file__).resolve().parent.parent
sym=base/'erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-symmetric-regular-f-projection'/'replay.py'
assert sha256((sym.parent/'SHA256SUMS').read_bytes()).hexdigest()=='119adf2f561c9b4b84dd8f04d3d5bcd20b064dcd337bbe7a98138b16cc4a22e2'
assert sha256(sym.read_bytes()).hexdigest()=='6be3890b982ef39813c6f85e7f6ba8f46c616016dcca4d04a91f224262ed4791'
code=sym.read_text().split('\nfrom pathlib import Path',1)[0]
# Only the genuine symmetric prefix is needed. Last/tenth/eleventh
# heads and the degree-dependent tests are not run here.
pp=code.split('\n    self.R0=',1)
assert len(pp)==2
head=pp[0]+'\n    return\n'+pp[1][pp[1].index('\n def quo('):]
exec(compile(head,str(sym),'exec'))
old=base/'erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-generic-finite-scales'/'replay.py'
assert sha256((old.parent/'SHA256SUMS').read_bytes()).hexdigest()=='7452359a978a0ffa796766fa828603f42c67e7065e08f25fd7b9268b2109e5d9'
assert sha256(old.read_bytes()).hexdigest()=='60832ed403fee3b42f985bf6d50b88ed2a128916cf5ec74596a08aeb426ea9c3'
g={'__file__':str(old)}
with redirect_stdout(StringIO()):
 exec(compile(old.read_text().split('guard.update(D_at_late=',1)[0],str(old),'exec'),g)
from flint import fmpq_mpoly_ctx, fmpq_mpoly, fmpq
from sympy.polys.domains.field import Field

CTX=fmpq_mpoly_ctx.get(('t','r'),'lex')
t0,r0=CTX.gens()
fst=lambda k: k if isinstance(k,fmpq_mpoly) else CTX.constant(k)
class RF:
 def __init__(self,n=0,d=1):
    if isinstance(n,RF):
        assert d==1;self.n,self.d=n.n,n.d;return
    n,d=fst(n),fst(d)
    if d==0:raise ZeroDivisionError
    if n==0:self.n,self.d=fst(0),fst(1);return
    g=n.gcd(d)
    raw=d//g
    w=1/raw.leading_coefficient()
    self.n,self.d=w*(n//g),w*raw
 def __bool__(self):return self.n!=0
 def __add__(self,b):
    if isinstance(b,int):b=RF(b)
    if not isinstance(b,RF):return NotImplemented
    if self.d==b.d:return RF(self.n+b.n,self.d)
    g=self.d.gcd(b.d)
    u,v=self.d//g,b.d//g
    return RF(self.n*v+b.n*u,self.d*v)
 __radd__=__add__
 def __neg__(self):return RF(-self.n,self.d)
 def __sub__(self,b):
    if isinstance(b,(RF,int)):return self+(-RF(b))
    return NotImplemented
 def __rsub__(self,b):
    if isinstance(b,(RF,int)):return RF(b)+(-self)
    return NotImplemented
 def __mul__(self,b):
    if isinstance(b,int):b=RF(b)
    if not isinstance(b,RF):return NotImplemented
    if not self or not b:return RF()
    g,h=self.n.gcd(b.d),b.n.gcd(self.d)
    return RF((self.n//g)*(b.n//h),(self.d//h)*(b.d//g))
 __rmul__=__mul__
 def __truediv__(self,b):
    if isinstance(b,int):b=RF(b)
    if not isinstance(b,RF):return NotImplemented
    return self*RF(b.d,b.n)
 def __rtruediv__(self,b):
    if isinstance(b,(RF,int)):return RF(b)/self
    return NotImplemented
 def __eq__(self,b):
    if isinstance(b,int):b=RF(b)
    if not isinstance(b,RF):return NotImplemented
    return self.n==b.n and self.d==b.d
 def __pow__(self,n):
    if n<0:return RF(self.d,self.n)**(-n)
    return RF(self.n**n,self.d**n)
 def __hash__(self):return hash(str(self.n)+':'+str(self.d))
 def __str__(self):return str(self.n)+'/'+str(self.d)
 def __repr__(self):return f'RF({self.n.degrees()};{self.d.degrees()})'

class RFDomain(Field):
 dtype=RF
 zero=RF(0)
 one=RF(1)
 is_Exact=True
 is_Field=True
 is_CharacteristicZero=True
 alias="custom_RFK"
 def __init__(self):pass
 def __hash__(self):return hash('RFDomain')
 def __str__(self):return 'QQ(t,r)'
 def __eq__(self,b):return isinstance(b,RFDomain)
 def characteristic(self):return 0
 def convert(self,a,base=None):
    if isinstance(a,RF):return a
    if isinstance(a,int):return RF(a)
    if not getattr(a,'is_Integer',False):
        raise CoercionFailed(str(type(a)))
    return RF(int(a))
 def new(self,a):return self.convert(a)
 def is_zero(self,a):return a.n==0
 def is_one(self,a):return a==self.one
 def is_negative(self,a):return False

def rd(v):
 return RF(CTX.from_dict({tuple(int(i)for i in k):int(z) for k,z in v.to_dict().items()}))
class EQ:
 def __init__(self,a=0,b=0):
    if isinstance(a,EQ):
        assert b==0;self.a,self.b=a.a,a.b;return
    self.a,self.b=RF(a),RF(b)
 def __bool__(self):return bool(self.a) or bool(self.b)
 def __neg__(self):return EQ(-self.a,-self.b)
 def __add__(self,u):
    if isinstance(u,(int,RF)):u=EQ(u)
    if not isinstance(u,EQ):return NotImplemented
    return EQ(self.a+u.a,self.b+u.b)
 __radd__=__add__
 def __sub__(self,u):
    if isinstance(u,(int,RF,EQ)):return self+(-EQ(u))
    return NotImplemented
 def __rsub__(self,u):
    if isinstance(u,(int,RF,EQ)):return EQ(u)+(-self)
    return NotImplemented
 def __mul__(self,u):
    if isinstance(u,(int,RF)):u=EQ(u)
    if not isinstance(u,EQ):return NotImplemented
    a,c=self.a,u.a
    b,d=self.b,u.b
    if b==0:return EQ(a*c,a*d)
    if d==0:return EQ(a*c,b*c)
    w=b*d
    return EQ(a*c-w*q0,a*d+b*c-w*q1)
 __rmul__=__mul__
 def inv(self):
    if self.b==0:return EQ(1/self.a)
    n=self.a*self.a-q1*self.a*self.b+q0*self.b*self.b
    return EQ((self.a-q1*self.b)/n,-self.b/n)
 def __truediv__(self,u):
    if isinstance(u,(int,RF,EQ)):return self*EQ(u).inv()
    return NotImplemented
 def __rtruediv__(self,u):
    if isinstance(u,(int,RF,EQ)):return EQ(u)*self.inv()
    return NotImplemented
 def __eq__(self,u):
    if isinstance(u,(int,RF)):u=EQ(u)
    if not isinstance(u,EQ):return NotImplemented
    return self.a==u.a and self.b==u.b
 def __pow__(self,n):
    if n<0:return self.inv()**(-n)
    a=EQ(1);b=self
    while n:
        if n%2:a*=b
        n//=2
        if n:b*=b
    return a
 def __hash__(self):return hash((self.a,self.b))
 def __repr__(self):return f'EQ({self.a!r},{self.b!r})'
 def __str__(self):return repr(self)
class EQDomain(Field):
 dtype=EQ
 zero=EQ(0)
 one=EQ(1)
 is_Exact=True
 is_Field=True
 is_CharacteristicZero=False
 def __init__(self):pass
 def __hash__(self):return hash('EQDomain')
 def __str__(self):return 'QQ(t,r)[z]/B10'
 def __eq__(self,arg):return isinstance(arg,EQDomain)
 def characteristic(self):return 0
 def convert(self,a,base=None):
    if isinstance(a,(EQ,int,RF)):return EQ(a)
    if not getattr(a,'is_Integer',False):
        raise CoercionFailed(str(type(a)))
    return EQ(int(a))
 def new(self,a):return self.convert(a)
 def is_zero(self,a):return not a
 def is_one(self,a):return a==self.one
 def is_negative(self,a):return False

B10=g['B10']
b0,b1,b2=(rd(B10[i].n)/rd(B10[i].d)for i in range(3))
q0,q1=b0/b2,b1/b2
K=EQDomain()
wx=EQ(0,1)
A=Chart(K,EQ(RF(t0)),EQ(RF(r0)))
x=A.x;R=A.R
def cp(pp):return R.from_dict({(j,):EQ(rd(v.n)/rd(v.d))for j,v in enumerate(pp.a)})
vnum=cp(g['Hg'])(wx); vden=cp(g['Dg'])(wx)
assert vden!=K.zero
raw=A.init_rows([])
D=[]
for i,row in enumerate(raw):
 if i<3:
    tap=A.EE[i](wx)*vden+A.FF[i](wx)*vnum
    if i==2:tap+=vden*(A.P(wx)-A.W(wx,K.zero))-(A.m(wx)+A.W(wx,K.one)-A.W(wx,K.zero))*vnum
 else:tap=15*(wx-2)*(vnum-vden*A.f(wx))
 D.append([A.quo(-row[-1],x-2),row[1],row[2],R(tap)])
H=det(D,R.one)
assert H.degree()==5
# Use the fixed variable u=tX so the quintic arithmetic is independent of t.
u=x
PF=A.d5(u).monic()
Theta=(u-1)*(132*u**7/7-330*u**6/6+300*u**5/5-120*u**4/4+20*u**3/3-u**2/2)
def pinv(a,b):
 aa,bb=a,b;u0,u1=R.one,R.zero
 while bb!=0:
    q,rr=divmod(aa,bb)
    aa,bb=bb,rr;u0,u1=u1,u0-q*u1
 assert aa.degree()==0
 return u0/aa[(0,)]
Tint=pinv(Theta%PF,PF)
tn=K.convert(A.t)
Z=R.from_dict({(i,):v/tn**i for (i,),v in H.items()})
# Compose in this ring cheaply by scaling each coefficient.
W=(Z*(u-2*tn)*Tint)%PF
cs=[W,(u*W)%PF,(u*u*W)%PF]
rows=[[q.get((j,),K.zero)for q in cs]for j in (1,2,3,4)]
# Homogenize the affine tenth recovery once at matrix level, then use
# polynomial (rather than rational) determinants.
u0,u1=g['sqrs'][0][0],g['sqrs'][0][1]
j0,j1=rd(u0.n)/rd(u0.d),rd(u1.n)/rd(u1.d)
d=CTX.constant(1)
for row in rows:
 for z in row:
    for dd in (z.a.d,z.b.d):d*=dd//d.gcd(dd)
dd=j0.d.gcd(j1.d)
j_0,j_1=j0.n*(j1.d//dd),j1.n*(j0.d//dd)
M=[[(z.a.n*(d//z.a.d))*j_1-(z.b.n*(d//z.b.d))*j_0 for z in row]for row in rows]
gg=M[0][0]
for rr in M:
 for x0 in rr:gg=gg.gcd(x0)
assert gg.degrees()==(109,36)
M=[[z//gg for z in row]for row in M]
assert all(z.degrees()==(131,33)for row in M for z in row)
from itertools import combinations
ns=[]
for ii in combinations(range(4),3):
 mc=det([M[j]for j in ii],CTX.constant(1))
 assert mc.degrees()==(393,99) and len(mc.to_dict())==31918
 ns.append(mc)
GG=ns[0]
for q in ns[1:]:GG=GG.gcd(q)
assert GG.degrees()==(0,0)
print('exact Q input: common matrix factor (109,36), residual entries (131,33), all four primitive minors (393,99) with GCD 1')

from fractions import Fraction
from flint import fmpq_poly
def nch(q):
 top={}
 for (i,j),v in q.to_dict().items():
    i,j=int(i),int(j)
    if j not in top or i>top[j][0]:top[j]=i,v
 st=[]
 for j,(i,a) in sorted(top.items()):
    while len(st)>=2:
        x,y=st[-2];u,v=st[-1]
        if (v-y)*(j-u)>(i-v)*(u-x):break
        st.pop()
    st.append((j,i))
 out={}
 for (j,i),(k,l) in zip(st,st[1:]):
    slope=Fraction(i-l,k-j)
    coeff=[top[s][1] if s in top and top[s][0]+s*slope==i+j*slope else 0 for s in range(j,k+1)]
    z=fmpq_poly(coeff)
    out[slope]=z/z.leading_coefficient()
 return st,out
f=rd(g['Fcurve']).n
hf,nf=nch(f)
from flint import fmpq
from collections import defaultdict
ZZ=fmpq_poly([0,1])
NN=35
zp=[ZZ**j for j in range(NN+1)]
def scale(f,k):
 supp=f.to_dict()
 peak=int(max(i+k*j for (i,j)in supp))
 rows=defaultdict(list)
 for (i,j),c in supp.items():
    e=peak-int(i+k*j)
    if e<NN:rows[e].append((int(j),c))
 return peak,dict(rows)
def ev(rows,u,n):
 powers=[fmpq_poly(1)]
 maxj=max(j for tab in rows.values()for j,c in tab)
 for j in range(maxj):powers.append((powers[-1]*u).truncate(n))
 return sum((zp[i]*sum((c*powers[j]for j,c in tab),fmpq_poly(0))
             for i,tab in rows.items() if i<n),fmpq_poly(0)).truncate(n)
def lift(rows,start):
 first=sum(c*start**j for j,c in rows[0])
 deriv=sum(j*c*start**(j-1) for j,c in rows[0] if j)
 assert first==0 and deriv!=0
 u=fmpq_poly([start])
 for j in range(1,NN):
    e=ev(rows,u,j+1)[j]
    if e!=0:u-=zp[j]*e/deriv
 assert ev(rows,u,NN)==0
 return u

assert f.degrees()==(126,36)
assert hf==[(0,60),(16,100),(31,125),(32,126),(36,126)]
assert {i:nf[i].degree()for i in nf}=={Fraction(-5,2):16,Fraction(-5,3):15,-1:1,0:4}
for q in ns:
 hg,ng=nch(q)
 assert hg==[(0,210),(42,315),(87,390),(90,393),(99,393)]
 assert nf[Fraction(-5,2)].gcd(ng[Fraction(-5,2)]).degree()==0
 assert nf[Fraction(-5,3)].gcd(ng[Fraction(-5,3)]).degree()==0
 for k,r0 in [(0,fmpq(212,61)),(-1,-fmpq(129,1060))]:
    m=nf[k].gcd(ng[k])
    assert m.degree()==1 and m(r0)==0
    assert nf[k].derivative()(r0)!=0
raw_degree=126*99+16*210+15*245+303+4*393
assert raw_degree==21384
for k,start,contact in [(0,fmpq(212,61),18),(-1,-fmpq(129,1060),9)]:
 _,fr=scale(f,k)
 z=lift(fr,start)
 for q in ns:
    _,gr=scale(q,k)
    out=ev(gr,z,NN)
    val=next((j for j,a in enumerate(out.coeffs())if a!=0),None)
    assert val==contact
assert raw_degree-18-9==21357
print('exact Q Newton contacts: two simple branches, orders 18 and 9 for each minor; resultant degree 21357')

from math import lcm,gcd
from flint import fmpz_mod_mpoly_ctx
def modular(a,C,p):
 den=1
 for v in a.to_dict().values():den=lcm(den,int(v.denominator))
 r={j:int(v.numerator)*(den//int(v.denominator))for j,v in a.to_dict().items()}
 co=0
 for v in r.values():co=gcd(co,v)
 assert co!=0
 return C.from_dict({j:v//co%p for j,v in r.items()})
for prime in (47,101):
 C=fmpz_mod_mpoly_ctx.get(('t','r'),prime,'lex')
 F0=modular(f,C,prime)
 aa=[modular(q,C,prime)for q in ns[:2]]
 assert F0.degrees()==(126,36) and all(r.degrees()==(393,99)for r in aa)
 rr=[F0.resultant(q,1)for q in aa]
 assert all(q.degrees()==(21357,0)for q in rr)
 if prime==47:
    G=rr[0].gcd(rr[1])
    assert G.degrees()==(20595,0)
    from flint import fmpz_mod_poly_ctx
    Rqp=fmpz_mod_poly_ctx(prime)
    gd=G.to_dict()
    gu=Rqp([int(gd.get((i,0),0))for i in range(20596)])
    assert sum(q.degree()for q,m in gu.factor_squarefree()[1])==1686
    Lt=C.from_dict({(i,0):int(z)for (i,j),z in F0.to_dict().items()if j==36})
    assert G.gcd(Lt).degrees()==(3,0)
    print('p47 common resultant residue factor degree 20595; squarefree degree 1686; gcd with the r leader degree 3')
print('first two resultant leaders are units modulo 47 and 101, on the stated paid input subchart')
