from symbolic import *
from math import prod
y=[Q(0),Q(1),Q(-4,5),Q(1,3),Q(1,12),Q(-37628,9585)]
g=[Q(0),Q(1,6),Q(-2,15),Q(5,1314),Q(25,43776),Z]
ff=causal(y,g,5,mon=True);dd=s.gcd(*[s.fraction(v)[0]for v in ff[3:5]]);print('g5 gcd',s.factor(dd))
rr=s.solve(dd,Z);assert len(rr)==1;g[-1]=rr[0];ff=causal(y,g,5,mon=True);print('early six true cuts',ff,flush=True);assert all(q==0 for q in ff[:5])and ff[5]!=0
w=[y[i]/(g[i]*prod(y[i]-y[j]for j in range(1,6)if j!=i))for i in range(1,6)]
L=Q(20);T=s.symbols('T')
for l in (20,50,100,150,300):
 L=Q(l);norm=[s.Rational((2*k+3)*(k+2),k+1)for k in range(6)]
 R=s.Poly(sum(norm[k]*sum(v*s.jacobi(k,1,1,2*x/L-1)for x,v in zip(y[1:],w))*s.jacobi(k,1,1,2*T-1)for k in range(6)),T).primitive()[1]
 cnt=R.count_roots(0,1);print('L',L,'distinct interior roots',cnt,flush=True)
 if cnt==5:break
assert cnt==5 and s.gcd(R,R.diff()).degree()==0
print('R',R.as_expr());print('roots',R.intervals(eps=Q(1,10**9)),flush=True)
import json
from pathlib import Path
out=dict(L=str(L),early_y=list(map(str,y)),early_g=list(map(str,g)),density_ascending=list(map(str,reversed(R.all_coeffs()))))
Path('live12-roots.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
