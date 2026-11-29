"""Independent geometry-only scalar/cubic/square reconstruction; does not need N."""
from flint import arb as R,arb_mat as M,ctx
from pathlib import Path
from math import prod
import json,sympy as S
ctx.dps=130
root=Path(__file__).resolve().parent.parent;data=json.loads((root/'dirk13-tilted-fourth-copy-real12/geometry.json').read_text());x=S.symbols('x');T=S.Poly(sum(S.Rational(t)*x**k for k,t in enumerate(data['T'])),x);rr=[]
for (lo,hi),m in T.intervals(eps=S.Rational(1,10**110)):
 assert m==1;lo,hi=R(str(lo)),R(str(hi));rr.append((lo+hi)/2+R(0,((hi-lo)/2).upper()))
L=R(data['L']);a=R(data['a']);s=-a;b=-5*a/3;old=[R(0),a,b,s];u=[R(t)/L for t in data['early_y']]+rr+[1-v for v in old];xn=[1-v for v in u[:9]]
def co(roots):
 p=[R(1)]
 for a in roots:p=[(p[k-1]if k else 0)-(a*p[k]if k<len(p)else 0) for k in range(len(p)+1)]
 return p
HH=[sum(t/(k+1)for k,t in enumerate(co(u[:i]+u[i+1:])))for i in range(13)];w=[a/prod(x-y for j,y in enumerate(u)if j!=i)for i,(a,x)in enumerate(zip(HH,u))];Q=list(map(R,data['Q']));lc=R(data['T'][-1]);g=[x*sum(t*x**k for k,t in enumerate(Q))/(lc*h)for x,h in zip(u[:9],HH)];B=lambda t:t*(t-a)*(t-b);tau=R(71)*a**6/264;P=[tau*B(x)/B(s)for x in xn]
rows=[[w[i]*xn[i]**k for i in range(9)]for k in range(6)]+[[w[i]*g[i]*xn[i]**k for i in range(9)]for k in range(3)];target=[-w[12]*tau*s**k for k in range(6)]+[sum(x*y for x,y in zip(row,P))for row in rows[6:]];MM=M(rows);assert 0 not in MM.det();V=list(MM.solve(M([[x]for x in target])));v=[x-y for x,y in zip(V,P)];h1=sum(w[i]*xn[i]**6*V[i] for i in range(9))+w[12]*tau*s**6;h2=sum(w[i]*g[i]*xn[i]**3*v[i] for i in range(9));h3=sum(w[i]*V[i]**2 for i in range(9))+w[12]*tau**2
print('Geometry-only 9×9 determinant:',MM.det().str(18));print('Full sixth scalar release moment:',h1.str(18),'normalized rooted defect', (78*h1).str(18));print('New signed cubic times x³ release:',h2.str(18));print('Full release square:',h3.str(18));assert all(0 not in a for a in [h1,h2,h3]);
