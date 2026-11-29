#!/usr/bin/env python3
"""Exact one-moving-clock chart, reusing the already audited signed-minor circuit."""
from pathlib import Path
import sys,math
from contextlib import redirect_stdout
import io
here=Path(__file__).resolve().parent;research=here.parent;tmp=sys.argv[:]
source=(research/'erk10-fifteen-cofinite-bounds/degree.py').read_text()
old='c=(10*t-6)/3; f=(94*t-13)/117; d=-(one+t)/2'
assert source.count(old)==1
source=source.replace(old,'c=-2*one; f=t-one/9; d=-one/2')
sys.argv=[tmp[0],'--exact-norm'];exec(compile(source,'existing-degree-on-fixed-cd.py','exec'))
qsq=A.sqf_list()[1]
prior=(research/'erk10-fifteen-cofinite-ramification/ramification.py').read_text()
ix=prior.index('h0=rad');end=prior.index('pp=list(')
src=prior[ix:end].replace('Q.degree()==213','Q.degree()==37')
assert src.count('Q.degree()==37')==1
exec(compile(src,'same-parity-sieve-on-fixed-cd.py','exec'))
assert Q.degree()==37 and toS(disc).degree()==8
# New primitive global scaling may differ: protect the regular reference at t=0 anew.
Y=S.symbols('Y')
def s0(z):
 return S.Poly.from_dict({(j,):S.Rational(v.numerator,v.denominator)for (i,j),v in z.items()if not i},(Y,),domain=S.QQ)
ct*=math.prod(abs(x.numerator)*x.denominator for x in map(Fraction,[s0(F3).nth(0),s0(disc).nth(0),s0(U).resultant(s0(Delta))]))
group=[0,0,5,5,5,1,2,3,4];budget=[112,12,8,8,8,0]
phys=research/'erk10-fifteen-cofinite-physical-bound';ns={'__file__':str(phys/'height.py')}
sys.argv=[tmp[0],str(Path(tmp[1])if len(tmp)>1 and not tmp[1].startswith('--') else research)]
with redirect_stdout(io.StringIO()):exec(compile((phys/'height.py').read_text(),str(phys/'height.py'),'exec'),ns)
allgraph=ns['memo'];width=6;Dgroup={}
for ky,i in allgraph.items():
 if ky[0]=='z':Dgroup[i]=tuple(int(q==group[ky[1]])for q in range(width))
 elif ky[0]=='add':Dgroup[i]=tuple(max(sum(Dgroup[k][q]*e for k,e in m)for m in ky[1:3])for q in range(width))
 else:
  assert ky[0]=='det';strips=ky[1];ds=[]
  for q in range(width):
   states={0:0}
   for row in strips:
    ns0={}
    for mask,w in states.items():
     for j,(a,m)in enumerate(row):
      if a and not (mask>>j)&1:
       n1=mask|1<<j;ns0[n1]=max(ns0.get(n1,0),w+sum(Dgroup[k][q]*e for k,e in m))
    states=ns0
   ds.append(states[(1<<len(strips))-1])
  Dgroup[i]=tuple(ds)
su=[sum(Dgroup[k][q]for k in ns['den']) for q in range(width)]
raw=sum(budget);cost=raw+sum(a*b for a,b in zip(su,budget));bush=112+12+2*8
# Base clock e is a fixed rational ±1/1130; its forbidden primes are in the fixed reference.
D=cost+bush+38*12+112
# Explicit test of strict Weil inequality using integer arithmetic, not floating point.
n=int(((78+math.sqrt(78**2+4*(D-1)))/2)**2)
while (n+1-D)**2<=78**2*n or n+1<=D:n+=1
while n-1+1>D and (n-D)**2>78**2*(n-1):n-=1
V=int((phys/'physical-vertical.hex').read_text().strip(),16)
bits=lambda P: sum(abs(int(c))for c in P.all_coeffs()).bit_length()
G=ct.bit_length()+(Q.degree()-1)*bits(Q)+Q.degree()*bits(Q.diff())+rr0.degree()*bits(LC)+LC.degree()*bits(rr0)
print('fixed c,d geometry: outer genus7, quadratic branch52, total genus39')
print('clock pole budgets (a,b); f; g; h; R; constants',budget,'multidegree totals',su)
print('physical support',cost,'bush',bush,'all boundary points',D,'effective good-prime threshold',n)
print('absolute bound p >= 2^'+str(G+V.bit_length()),'geometric size exponent',G,'physical bits',V.bit_length())
for p in (167,int(S.nextprime(n)),1000003):print('test prime',p,'geometry',good_geometry(p),'physical',V%p!=0)
