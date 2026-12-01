from geometry import *
from fractions import Fraction as QF
jt=SourceFileLoader('oddSixFormalJetControl',str(R/'sdirk-eight-depth-nine-quartic-rank-three/jets.py')).load_module()
def compose(a,X,n,h):
 z=[Q([])for _ in range(n+1)]
 for t,f in a.items():
  if t>n:continue
  t=int(t);p=[Q([])]*(n+1-t)
  for c in reversed(list(f)):
   p=[sum((p[i]*X[j-i]for i in range(j+1)),Q([]))%h for j in range(n+1-t)];p[0]=(p[0]+c)%h
  for j,y in enumerate(p):z[t+j]=(z[t+j]+y)%h
 return z
def simple(a,b,hh,n):
 h=Q(hh);x=[Q([0,1])%h]+[Q([])]*n;den=Q(a[0]).derivative()%h;o,inv,_=den.xgcd(h);assert o.is_one()
 for k in range(1,n+1):r=compose(a,x,k,h);assert all(v.is_zero()for v in r[:-1]);x[k]=(-r[k]*inv)%h
 assert all(v.is_zero()for v in compose(a,x,n,h));r=compose(b,x,n,h);assert all(v.is_zero()for v in r[:-1])and not r[-1].is_zero()
def audit(M,W):
 deg=M.degrees()[1];a1=(-3,1);a2=(-2,1);a3=(-4,1);j1=(23,-14,2);j2=(11,-10,2);im=(1,1);g4=(24,120,200,140,35);hf=QF(1,2)
 tab=({42:[{j1:[(1,1,12)],a2:[(1,2,6)],a3:[(hf,4,6)],a1:[(hf,2,15),(1,2,18)]},{g4:[(1,1,2)],im:[(1,4,12)]}],
       48:[{j1:[(1,1,12)],a1:[(hf,2,15)],j2:[(hf,4,6)],a3:[(hf,4,6),(2,2,24)]},{a2:[(1,1,9)],im:[(1,5,12),(2,4,12)]}]}[deg])
 for inf,sl in enumerate(((-1,0),(0,1))):
  total=min((-1 if inf else 1)*i for i,j in M.to_dict()if j==deg)*108;found=set();nr=0
  for s in sl:
   _,m=jt.moment(M,s,inf);wv,w=jt.moment(W,s,inf);mf,wf=map(jt.stripped,(m[0],w[0]));nr+=mf.degree();total+=mf.degree()*wv
   for h,ex in mf.factor()[1]:
    if not(wf%h).is_zero():continue
    key=tuple(map(int,h));found.add(key);rows=tab[inf][key];assert sum(n for t,n,v in rows)==ex
    for t,n,v in rows:
     _,f=jt.jets(m,QF(t),h);cost,k=jt.jets(w,QF(t),h);assert len(f)-1==n
     if inf and (key==g4 or key==a2):assert ex==1;simple(m,w,h,v)
     else:assert cost==v and jt.coprime(f,k,h)
     total+=n*v*h.degree()
  assert found==set(tab[inf])and nr==deg and total=={(42,0):126,(42,1):-23644,(48,0):174,(48,1):-26571}[deg,inf];print('independent derivative and Horner jets',deg,'infinity'if inf else'origin','degree/valuation',total,flush=True)
