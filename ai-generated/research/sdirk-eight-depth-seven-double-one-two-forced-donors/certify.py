from pathlib import Path
from importlib.machinery import SourceFileLoader
from itertools import permutations
R=Path(__file__).resolve().parent.parent/'sdirk-eight-depth-seven-no-singleton-first';o=SourceFileLoader('oldprefix',str(R/'certify.py')).load_module();F=o.F;g=o.g;cs,ns,ps,d,val=o.run()
nodes=[1-x for x in cs];q=[F(1)]
for a in nodes:q=[F(v-a*w) for v,w in zip([F(0)]+q,q+[F(0)])]
I=[F(sum((v/(j+i+1) for j,v in enumerate(q)),F(0))) for i in range(3)]
A=F(I[2]-8*g*I[1]+10*g*g*I[0]);B=F(g*I[1]-7*g*g*I[0]);C=F(g*g*I[0]);w=[A,B,C]
def sh(w):
 a,b,c=w
 return [F(-4*c),F(a-3*c),F(b+6*c)]
T=[w,sh(w),sh(sh(w))];de=F(0)
for r in permutations(range(3)):
 z=F(1)
 for i,j in enumerate(r):z=F(z*T[i][j])
 de=F(de+(-1)**sum(a>b for i,a in enumerate(r) for b in r[i+1:])*z)
assert de.degree()==41 and o.fld(de)=='928ef01ea704b62aa836c9ead98bfcfb3844e497c54e5d1dd7618e1d481bae2d' and F(de*o.inv(de))==1;print('norm true nodal deg',de.degree(),o.fld(de))
for p,z in [(101,17),(103,3)]:
 def sp(f):
  q=0
  for h in reversed(f):q=(q*z+int(h.p)*pow(int(h.q)%p,-1,p))%p
  return q
 print(p,z,'nodes',list(map(sp,nodes)),'local coefficients',list(map(sp,w)),'norm=',sp(de))
