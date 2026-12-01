from importlib.machinery import SourceFileLoader
from pathlib import Path
from flint import fmpq_poly as Q
import json
R=Path(__file__).parent;z=SourceFileLoader('z',str(R/'means.py')).load_module();pol=json.loads((z.R/'candidates.json').read_text())['factors']
def run(d):
 p=Q(pol['d'+str(d)]);zero=Q([]);one=Q([1]);g=Q([0,1]);F=lambda x:Q(x)%p
 def inv(x):G,A,B=x.xgcd(p);assert G==1;return F(A)
 def coeff(P,i,j):
  D={k[0]:v for k,v in P.to_dict().items() if k[1:]==(i,j)};return F(Q([D.get(h,0) for h in range(1+max(D,default=-1))]))
 M=[[coeff(A,i,j) for i,j in [(1,1),(1,0),(0,1),(0,0)]] for A in z.F[:3]];a=0;pv=[]
 for i in range(4):
  j=next((j for j in range(a,3) if M[j][i]!=0),None)
  if j==None:continue
  pv.append(i);M[a],M[j]=M[j],M[a];r=inv(M[a][i]);M[a]=[F(q*r) for q in M[a]]
  for j in range(3):
   if j!=a:r=M[j][i];M[j]=[F(q-r*v) for q,v in zip(M[j],M[a])]
  a+=1
 print('degree',d,'pivots',pv)
 if pv==[0,1,2]:
  W,x,y=[F(-r[-1]) for r in M];print('xy consistent',F(x*y)==W,'true all residuals zero',[sum((coeff(A,i,j)*x**i*y**j for i in range(3) for j in range(3)),zero)%p==0 for A in z.F]);return
 if len(pv)<3:
  print('reduced linear matrix',[[ ('0' if x==0 else ('1' if x==1 else ('K'+str(x.degree())))) for x in r] for r in M])

  _,A,B,C=M[0];delta=F(C-A*B);print('rank1 defect',delta.degree())
  def trim(f):
   f=[F(q) for q in f]
   while f and f[-1].is_zero():f.pop()
   return f
  def add(f,h):return trim([(f[i] if i<len(f) else zero)+(h[i] if i<len(h) else zero) for i in range(max(len(f),len(h)))])
  def mul(f,h):
   v=[zero]*(len(f)+len(h)-1)
   for i,t in enumerate(f):
    for j,s in enumerate(h):v[i+j]+=t*s
   return trim(v)
  def power(f,n):
   r=[one]
   for i in range(n):r=mul(r,f)
   return r
  def gcd(a,b):
   a,b=trim(a),trim(b)
   while b:
    v=inv(b[-1]);b=[F(t*v) for t in b]
    while len(a)>=len(b):
     k=len(a)-len(b);a=add(a,[zero]*k+[F(-a[-1]*t) for t in b])
    a,b=b,a
   if not a:return []
   v=inv(a[-1]);return [F(t*v) for t in a]
  assert delta!=0 and pv==[0]
  if delta:
   num=[-C,-A];den=[B,one];G=[]
   for a in z.F[3:]:
    dd=max(k[2] for k in a.to_dict());f=[]
    for i in range(3):
     for j in range(dd+1):f=add(f,[zero]*i+mul([coeff(a,i,j)],mul(power(num,j),power(den,dd-j))))
    G=gcd(G,f)
   assert len(G)-1=={5:1,7:2,17:2,28:1}[d];print('actual finite first-clock degree',len(G)-1)
   return G,A,B,C
