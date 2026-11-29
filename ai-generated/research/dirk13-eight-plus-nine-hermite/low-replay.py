"""Check the literal new live stage purity and the old compressed-error space."""
import sys,json
from branch import O,A0,DD,co,x,Br,sig,coeff,mod,Q,P,linear,r,pw,ev,mul,inv,dot,prod,I,Z,cache
from itertools import combinations_with_replacement,product
from branch import parts
d=json.load(open(sys.argv[1]));conv=lambda v:P(list(map(Q,v)))
AA=[[conv(t)for t in row]for row in d['A']];cc=list(map(conv,d['c']))
assert len(AA)==17 and cc==co+x
L=[[]];taps=[];gs=[];v7=[];scale=[]
for n in range(1,8):
 L.append([])
 for pa in parts(n-1):
  for sel in product(*[combinations_with_replacement(L[s],pa.count(s))for s in sorted(set(pa))]):
   t=tuple(j for h in sel for j in h);v=[I]*17
   for j in t:v=[mul(e,f)for e,f in zip(v,taps[j])]
   den=n*prod(gs[j]for j in t);poly=P([0]*(n-1)+[Q(n,den)])
   assert all(ev(poly,cc[i])==v[i]for i in [0,5,7,*range(8,17)])
   dpoly=P([dot(row,v[:8])[0]for row in DD]);delta=poly-dpoly
   assert all(not dot(row,v[:8]).degree()>0 for row in DD)
   if n<=5:assert not delta
   if n==6:
    q,rem=divmod(delta,sig);assert not rem and q.degree()<=0;scale.append(q[0])
   if n==7:
    q,rem=divmod(delta,Br);assert not rem;v7.append(q)
   L[n].append(len(gs));gs.append(den);taps.append([dot(row,v)for row in AA])
 print('size',n,'old three copies and all nine new elementary profiles equal (n/gamma)*c^(n-1):',len(L[n]))
assert any(scale)and len(v7)==48
assert all(linear([[r(q[k])for q in v7]for k in range(4)],[r(int(i==j))for i in range(4)]) is not None for j in range(4))
print('size-six errors: nonzero and exactly span sigma. size-seven decoded errors: span B * P3 (dimension four).')
