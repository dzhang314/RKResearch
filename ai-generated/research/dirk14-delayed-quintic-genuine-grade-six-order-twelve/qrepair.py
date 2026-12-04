from qphysical import *
from predecessor import tr,sz,fact
def repaired():
 H=actual(7);c,b,g,f,v,a=map(H.get,('c','b','g','f','v','a'));S=H['S'];L=H['L'];cx=H['cx'];hp=[H['h']];sx=[b*g*(1-x)**2 for b,g,x in zip(b,g,c)];extra=[[z**6 for z in cx],[t*x*x for t,x in zip(f,cx)],v];cols=S+extra
 def lA(r):return [sum((r[i]*a[i][j]for i in range(20)),Z)for j in range(20)]
 sr=lA(sx);re=[dot(sr,p)for p in extra];check([dot(sr,p)for p in S],'1e-68')
 u0=M([row[-8:]for row in L+[sx]]);nz(u0.det());uu=[Z]*12+u0.solve(M([[Z]]*7+[[O]])).entries()
 from itertools import combinations
 idx=max(combinations(range(13),12),key=lambda ji:float(abs(M([[p[j]for j in ji]for p in cols]).det()).upper()));sm=M([[p[j]for j in idx]for p in cols]);nz(sm.det());zv=sm.solve(M([[Z]]*9+[[-z]for z in re])).entries();rr=[Z]*20
 for j,val in zip(idx,zv):rr[j]=val
 for i in range(12,20):
  for j in idx:a[i][j]+=uu[i]*rr[j]
 check([dot(lA(sx),p)for p in cols],'1e-58');check([dot(row,uu)for row in L],'1e-65');check([dot(rr,p)for p in S],'1e-65');assert all(x.is_zero()for i,row in enumerate(a)for x in row[i+1:]);print('rank-one repair pivots',u0.det().str(10),sm.det().str(10),'three genuine initial residuals',*[t.str(10)for t in re]);return H
