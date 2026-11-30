"""Exact five-live cubic Newton gate and all degree-120 p=17 fibres."""
import sympy as S
import flint as F
from itertools import combinations, permutations

Z=S.symbols("Z")
C=F.fmpz_mpoly_ctx.get(['x','s'])
x,s=C.gens()
Js=[S.Poly(S.jacobi(j,0,1,2*Z-1),Z) for j in (4,5,6,7)]
cs=[[int(j.nth(k)) for k in range(j.degree()+1)] for j in Js]
den=12*s-9
n=12-10*s*s-8*s
L=10*den
c2,c1,c0=10*n,-12*(n+den),3*n+4*den
one=x**0; zero=0*x
R=[(one,zero,zero),(zero,one,zero),(zero,zero,one)]
for k in range(3,8):
 r0,r1,r2=R[-1]
 R.append((-c0*r2,L*r0-c1*r2,L*r1-c2*r2))
M=[
 [sum(c*(x**i) for i,c in enumerate(J)) for J in cs],
 [sum(c*(x*s)**i for i,c in enumerate(J)) for J in cs],
]+[[sum(c*x**i*L**(5-max(0,i-2))*R[i][k] for i,c in enumerate(J)) for J in cs] for k in (2,1,0)]
def det(A):
 m=len(A)
 res=zero
 for p in permutations(range(m)):
  sign=(-1)**sum(a>b for i,a in enumerate(p) for b in p[i+1:])
  term=one
  for i,j in enumerate(p):term*=A[i][j]
  res+=sign*term
 return res
def prim(f):
 g=f.content()
 return f//g if g else f
def strip(f,fs):
 powers=[]
 for g in fs:
  k=0
  while True:
   q,r=divmod(f,g)
   if r:break
   f=q;k+=1
  powers.append(k)
 return prim(f),powers
ledger=[]
D=[]
for r in combinations(range(5),4):
 f=det([M[i] for i in r])
 g,ps=strip(f,[x,s,s-1,4*s-3])
 ledger.append((g.degrees(),ps))
 D.append(g)
assert ledger==[((16,15),[6,0,1,5]),((16,14),[6,1,1,5]),
                ((16,14),[6,1,1,5]),((16,9),[6,0,1,10]),((16,14),[6,1,1,10])]

A=D[0].resultant(D[1],0); B=D[0].resultant(D[2],0)
assert A.degrees()==(0,392) and B.degrees()==(0,400)
H=prim(A.gcd(B))
Fs,ps=strip(H,[s,s-1,4*s-3,5*s-3,10*s*s-15*s+6])
assert H.degrees()==(0,252) and ps==[32,32,20,16,16]
print("exact projected degrees 392/400, gcd degree 252, guarded residual degree 120")
assert Fs.degrees()==(0,120)
coeff=[int(Fs[(0,j)]) for j in range(121)]
def coeffmap(cf,P,f,si):
 ds=f.to_dict()
 C=[cf.zero() for k in range(f.degrees()[0]+1)]
 sj=[cf.one()]
 for _ in range(f.degrees()[1]):sj.append(sj[-1]*si)
 for (i,j),a in ds.items(): C[i]+=int(a)*sj[j]
 return P(C)
def kdet(A,K):
 m=len(A);res=K.zero()
 for pv in permutations(range(m)):
  term=K((-1)**sum(a>b for i,a in enumerate(pv) for b in pv[i+1:]))
  for i,j in enumerate(pv):term*=A[i][j]
  res+=term
 return res

sb,t,a=S.symbols("s t a")
ga=t**3+a*t*t-(6*a+6)*t/5+(3*a+4)/10
I=S.integrate(t*(t-1)*ga,(t,0,sb))
assert S.expand(I-sb**2*(sb-1)**2*(10*sb*sb+12*sb*a+8*sb-9*a-12)/60)==0
num=12-10*sb*sb-8*sb
assert num.subs(sb,S.Rational(3,4))==S.Rational(3,8)
ss=S.cancel(num/(12*sb-9))
gS=ga.subs(a,ss)
assert S.cancel(gS.subs(t,1)+(sb-1)*(5*sb-3)/(15*(4*sb-3)))==0
assert S.cancel(gS.subs(t,sb)-sb*(sb-1)*(10*sb*sb-15*sb+6)/(15*(4*sb-3)))==0

p=17
pc=F.fmpz_mod_poly_ctx(p)
F0=pc(coeff)
assert F0.degree()==120 and all(int(F0(r))!=0 for r in [0,1,3*pow(4,-1,p)%p])
assert all(c[-1]%p for c in cs)
unit, items0 = F0.factor()
items=sorted(items0,key=lambda f:(f[0].degree(),[int(c) for c in f[0].coeffs()]))
fprod=pc([int(unit)])
for f,e in items:
 assert f.is_irreducible()
 fprod*=f**e
assert fprod==F0
assert [(f.degree(),e) for f,e in items]==[(n,1) for n in [1,1,7,36,75]]
table=[]
for f,e in items:
 K=F.fq_default_ctx(modulus=f.monic())
 P=F.fq_default_poly_ctx(K)
 si=K.gen()
 ds=[coeffmap(K,P,q,si) for q in D]
 lc=[i for i,q in enumerate(ds) if q.degree()==16]
 assert lc
 h=ds[0]
 for d in ds[1:]: h=h.gcd(d)
 assert h.degree()==1
 xi=-h[0]/h[1]
 assert xi!=K.zero() and all(q(xi)==K.zero() for q in ds)
 zz=xi*si
 av=(12-10*si*si-8*si)/(12*si-9)
 MM=[[coeffmap(K,P,m,si)(xi) for m in rr] for rr in M]
 for rows in combinations(range(5),3):
  co=[(-1)**j*kdet([[MM[i][k] for k in range(4) if k!=j] for i in rows],K) for j in range(4)]
  if co[3]!=K.zero(): break
 else: raise AssertionError("no rank three degree-seven pivot")
 Ppol=sum(co[i]*P(c) for i,c in enumerate(cs))
 g=P([(3*av+4)*xi**3/10,-(6*av+6)*xi**2/5,av*xi,1])
 Y=P.gen()
 assert Ppol.degree()==7 and g.degree()==3
 Q,rem=divmod(Ppol,g*(Y-xi)*(Y-zz))
 assert rem==0 and Q.degree()==2
 J=P([0]+[g[k]/(k+1) for k in range(4)])
 U=P([J(1)])-J
 assert U.degree()==4 and U(1)==0
 assert Q.gcd(U).degree()==0
 table.append((f.degree(),lc[0],rows))
print("p=17: all five algebraic fibres are coprime at the full upper gate")
print("(factor degree, leading x polynomial, independent row triple):",table)
