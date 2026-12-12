from pathlib import Path
from flint import fmpz_poly
from hashlib import sha256
base=Path(__file__).resolve().parent.parent
pins=[["erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-exact-resultant-degree","9b09487d7e7e4683298b17b8a44e0c3952873fa3407001dc5c9cf2006e86933b"],["erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-order-four-origin-disc","1b6d0193de4b5c36d2f9ccedca03e364f145e4354a826e3a167a23f78434363a"],["erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-evaluated-leader-drop-old-clock-map","0c17bb31daf13386606ec29b7f5f245ce833009ebfd4f25a17c09356ebe0fb5b"]]
for name,sum0 in pins:
 assert sha256((base/name/'SHA256SUMS').read_bytes()).hexdigest()==sum0
f=base/pins[1][0]/'replay.py'
assert sha256(f.read_bytes()).hexdigest()=='1db0aeaa4f234b382e7166268b24601aa20a5f1510e1da68c9a7c7b05524d660'
ns={'__file__':str(f)}
exec(compile(f.read_text().split('from flint import fmpq_poly,fmpz_poly',1)[0],str(f),'exec'),ns)
F,Ms=ns['F'],ns['Ms']
to=lambda a,k=0:fmpz_poly([a.get((k,j),0)for j in range(40)])
F0=to(F)
factors=F0.factor()[1]
print('exact F(0,r) factorization',[(h.degree(),e,str(h))for h,e in factors])
G=F0
for a in Ms:G=G.gcd(to(a))
print('exact all-axis common factorization',[(h.degree(),e,str(h))for h,e in G.factor()[1]])

from fractions import Fraction
from math import comb,gcd
from itertools import permutations,combinations
from flint import fmpz_mod_poly_ctx
mod=fmpz_mod_poly_ctx(47);x=mod.gen()
def trans(g):
 out={}
 for (i,k),c in g.items():
   i,k,c=int(i),int(k),int(c)
   for j in range(k+1):
       out[i,j]=out.get((i,j),0)+c*comb(k,j)*2**(k-j)
 return {u:c for u,c in out.items()if c!=0}
C=trans(F);M0=[trans(g)for g in Ms]
def v47(n):
 a=0
 while n%47==0:a+=1;n//=47
 return a
def pareto(g):
 z=[]
 m=100000
 for i,j in sorted(g):
     if j<m:z.append((i,j));m=j
 return z
def hull(g):
 zz=[]
 for a in pareto(g):
   while len(zz)>=2 and (zz[-1][0]-zz[-2][0])*(a[1]-zz[-1][1])-(zz[-1][1]-zz[-2][1])*(a[0]-zz[-1][0])<=0:
      zz.pop()
   zz.append(a)
 return zz
H=hull(C)
print('r=2 lower exact F hull and p-valuations',[(u,v47(C[u]))for u in H],flush=True)

from flint import fmpq_poly
assert H==[(0,13),(13,0)] and all(v47(C[u])==0 for u in H)
F13=fmpz_poly([C.get((i,13-i),0)for i in range(14)])
fac=F13.factor()[1]
assert all(i+j>=13 for i,j in C)
expected=[(fmpz_poly(v),e)for v,e in (([-3,-296,1920],1),([-19,14190,140800,2880000],1),([-1629,-126525,6043600,205024000,1963520000,14336000000],1),([1,80],3))]
assert fac==expected
print('exact F13 factors:',[(h.degree(),e,str(h))for h,e in fac],flush=True)
mins0=[min(i+j for i,j in g) for g in M0]
print('true minimal total degrees of all M entries',mins0,flush=True)
assert mins0==[12]*12
MM=[fmpz_poly([g.get((i,12-i),0)for i in range(13)])for g in M0]
mins=ns['mins'](ns['reshape'](MM),3)
G=F13
for g in mins:G=G.gcd(g)
assert G.degree()==8 and G.factor()[1]==[expected[i]for i in (1,0,3)]
print('exact common tangent factorization:',[(h.degree(),e,str(h))for h,e in G.factor()[1]],flush=True)
R=mod([int(c)for c in G.coeffs()])
print('true reduced common tangent degree and factors',R.degree(),R.monic().factor()[1],flush=True)
for h,e in fac:
 hp=mod([int(c)for c in h.coeffs()])
 print('exact factor',h.degree(),e,'used residue factors',hp.gcd(R).factor()[1],
       'true common exponent',next((ee for hh,ee in G.factor()[1]if hh==h),0),flush=True)

Fbar=mod([int(v)for v in F13.coeffs()]).monic()
assert Fbar==mod([31,12,43,23,8,14,15,18,6,38,46,28,27,1])
Gbar=Fbar
for m in mins:Gbar=Gbar.gcd(mod([int(v)for v in m.coeffs()]))
Gbar=Gbar.monic()
assert Gbar==(x+24)**2*(x+10)**3*(x+26)*(x+23)*(x*x+36*x+2)
assert Gbar==R.monic()*(x+24)
assert [i for i in range(47)if Gbar(i)==0]==[21,23,24,37]
assert all((x*x+36*x+2)(i)!=0 for i in range(47))
print('true modular tangent gcd degree9: four rational residues 21,23,24,37 and irreducible quadratic')

import sympy as s
k,z,X=s.symbols('k z X');c=lambda v:s.cancel(v)
j=1/(3*k);e=-2/(3*k);xi=c((e-2)/j);ga=c(20-8*e+3*j)
D2=5+12*k;a=12*k;D1=-3+12*k
zz=c(-(D2/a+ga*(2*xi-1)/4)/(2*(1-2*xi)))
bb=c(ga/4-2*zz)
P=c(2*bb/(D1/a-zz))
chi=c(1-3*j/(2*P))
E=c(2*zz-2*chi/3-3*e+3*j/2+s.Rational(14,3))
Q=X*X-e*X+j
T=X*X-(2+xi*P)*X+P
assert (zz,bb,P,E)==(c(s.Rational(5,2)+s.Rational(3,4)/k),1/(12*k),-1/(3*(3*k+2)),c(6+2/k))
def num(f):return s.numer(c(f))
F=[k,5+12*k,3*k+2,3*k-1,Q.subs(X,1),s.discriminant(T,X),T.subs(X,1),s.resultant(Q,T,X),s.resultant(T,zz*X+bb,X),E]
print('exact numerators',[s.factor(num(w))for w in F])
G=s.Poly((z+24)**2*(z+10)**3*(z+26)*(z+23)*(z**2+36*z+2),z,modulus=47)
expected=[1,1,1,1,z-23,1,1,1,1,z+10]
for i,q in enumerate(F):
 v=s.Poly(num(q).subs(k,-(80*z+5)/12),z)
 Z=s.Poly(sum(int(a.p)*pow(int(a.q),-1,47)*z**j[0]for j,a in v.terms()),z,modulus=47)
 answer=s.gcd(G,Z).as_expr()
 assert answer==expected[i]
 print('guard gcd',i,answer)

print('necessary valuation and physical initial forms only; no disc exclusion')
