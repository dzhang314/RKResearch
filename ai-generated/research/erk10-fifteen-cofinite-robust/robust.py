#!/usr/bin/env python3
"""Primes that can destroy geometric irreducibility, not merely smooth branch configuration."""
from pathlib import Path
import sys,math
from fractions import Fraction as F
from functools import reduce
import sympy as S
from contextlib import redirect_stdout
import io
here=Path(__file__).resolve().parent;root=here.parent
src=(root/'erk10-fifteen-cofinite-fixed-outer/fixed.py').read_text()
# Stop after monic curve and radicand norm.  Capture the full content pre-primitive instead of a special value.
a,b='A=A.clear_denoms(convert=True)[1].primitive()[1];sq=A.sqf_part()','content_A=int(A.clear_denoms(convert=True)[1].content());A=A.clear_denoms(convert=True)[1].primitive()[1];sq=A.sqf_part()'
f=(root/'erk10-fifteen-cofinite-bounds/degree.py').read_text().replace(a,b)
assert 'content_A='in f
f=f.replace('c=(10*t-6)/3; f=(94*t-13)/117; d=-(one+t)/2','c=-2*one; f=t-one/9; d=-one/2')
sys.argv=[sys.argv[0],'--exact-norm'];ns={}
with redirect_stdout(io.StringIO()):exec(compile(f,'fixed-degree.py','exec'),ns)
U,F3,DD,RR,Ds,As,content_A=map(ns.__getitem__,['U','F3','disc','rad','disc','A','content_A'])
tvar,y=S.symbols('t y')
def primitive(z):
 p=z.clear_denoms(convert=True)[1];return p.primitive()[1]
co_uv=lambda j:S.Poly.from_dict({(k,):int(v)for(i,k),v in U.items()if i==j},y,domain=S.ZZ)
alpha,beta,gamma=[co_uv(j)for j in [2,1,0]]
disc=primitive(ns['toS'](DD));q=primitive(next(u for u,n in As.sqf_list()[1]if n==1))
J=primitive(beta**2-4*alpha*gamma)
# Any specialized square P(X) with P(a) nonzero has the normalized formal sqrt series.
# If its degree is ≤2m, the coefficients above m vanish. One nonzero failure suffices.
def sq_fail(poly,offset):
 X=poly.gens[0];p=poly.shift(offset);rows=[F(p.nth(i))for i in range(1+p.degree())];c=rows[0]
 if not c:return 0
 m=(p.degree()+1)//2;s=[F(1)]
 V=[]
 for j in range(1,2*m+1):
  v=(rows[j]if j<len(rows)else F(0))/c-sum(s[i]*s[j-i]for i in range(1,j)if i<len(s)and j-i<len(s))
  if j<=m:s.append(v/2)
  else:V.append(v)
 nonzero=[v for v in V if v]
 assert nonzero
 return int(abs(2*c.numerator)*math.gcd(*[x.numerator for x in nonzero])*math.lcm(*(v.denominator for v in nonzero)))
def sq_guard(poly):
 return math.gcd(*(sq_fail(poly,x)for x in list(range(-4,6))))
def resguard(ps):
 # A common root forces every pairwise resultant (including nonprimitive scale) to vanish.
 return math.gcd(*(int(abs(a.resultant(b)))for i,a in enumerate(ps)for b in ps[i+1:]))
# Reduction of these primitive polynomials reflects their true scalings.
dr=lambda u:math.lcm(*(int(c.denominator)for c in u.values()))
cr=lambda u:math.gcd(*(int(c*dr(u))for c in u.values()))
fac=math.prod([abs(ns['gcd']),abs(ns['denom']),dr(RR),cr(RR),content_A,
               int(ns['toS'](DD).clear_denoms(convert=True)[1].content()),(beta**2-4*alpha*gamma).content()])
cz=ns['F'];tc=[S.Poly.from_dict({(i,):int(x)for(i,j),x in z.items()if not j},tvar,domain=S.ZZ)for z in cz]
go=[('u-content and alpha',abs(alpha.content())*abs(tc[-1].content())),('no-constant-u',resguard([alpha,beta,gamma])),('no-vertical-fibre',resguard(tc)),('J irreducible quadratic',sq_guard(J)),('outer cubic discriminant',sq_guard(disc)),('head norm',sq_guard(q)),('twisted head norm',sq_guard(q*disc)),('scales',fac)]
N=math.lcm(*(int(v) for _,v in go));assert N
print('input degrees J, outer disc, odd head norm',J.degree(),disc.degree(),q.degree(),flush=True)
for tag,val in go:print(tag,'bits',int(val).bit_length(),'small primes/residual',end=' ');ff=S.factorint(abs(int(val)),limit=10000);print([(int(p)if int(p).bit_length()<100 else ('bits'+str(int(p).bit_length())),n)for p,n in ff.items()],flush=True)
print('combined bitlength',N.bit_length(),flush=True)
Path(__file__).with_name('geometry-guard.hex').write_text(format(N,'x')+'\n')
