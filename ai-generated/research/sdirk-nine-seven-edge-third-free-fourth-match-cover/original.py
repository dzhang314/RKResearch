from field import C,z,q,u,N,one,zero,coef,dg
from pencil import ca,minors,gaps
from flint import nmod_poly as P
from itertools import combinations
from hashlib import sha256
from pathlib import Path
import json,sys
sys.set_int_max_str_digits(0)
PL=[(233,85),(1009,277)]
def redtext(s,vs):
 a=s.replace(' ','').strip('()').replace('-','+-');out=[0]*len(vs)
 for t in a.split('+'):
  if not t:continue
  if 'a' in t:
   k,sep,g=t.partition('a');k=k.rstrip('*');k=('-1' if k=='-' else '1')if k in('-','')else k;d=1 if g==''else int(g.removeprefix('^'))
  else:k,d=t,0
  h,sep,b=k.partition('/');h=int(h);b=int(b) if b else 1
  for i,(p,v)in enumerate(vs):out[i]=(out[i]+(h%p)*pow(b,-1,p)*pow(v,d,p))%p
 return out
def rootplaces():
 out=[]
 for p,qp in PL:
  X=P([0,1],p);up=sorted(int(v)for v,e in (X*X-2*X-1).roots())[0];alpha=(qp+up)%p
  f=P([int(c.p)*pow(int(c.q),-1,p)%p for c in N],p);assert f.degree()==16 and not f(alpha) and f.derivative()(alpha);out.append((p,alpha))
 return out
def exact(c):
 qq,uu=C(q),C(u);a,b=ca(qq,uu,z,C,lambda k:one/k,c);ds=b['ds'];ns=b['ns'];common=ds.gcd(ns)
 assert dg(common)==0
 row=[]
 for i,r in zip(b['idx'],a):
  v=(z-3*qq)if i<4 else b['sc'] if i==4 else one
  ct=[]
  for co in r:
   elem=[C.euclidean_divrem(k,v)for k in co];assert all(j.is_zero()for k,j in elem);ct.append([k for k,j in elem])
  row.append(ct)
 ar=[[],[]];dig=sha256();dsout=[]
 for ix,ms in minors(row,zero,one):
  gap=one
  for g in gaps(b,ix):
   if dg(g)>0:gap=gap*g
  mm=[C.euclidean_divrem(v,gap)for v in ms];assert all(r.is_zero()for k,r in mm);ff=[k for k,r in mm];mmc=[coef(k)for k in ff];degrees=[len(k)-1 for k in mmc];assert degrees==[degrees[0]-i for i in range(5)];dsout.append(degrees[0]);v=[[],[]]
  for k in mmc:
   parts=[[],[]]
   for h in k:
    ss=repr(h);dig.update((ss+'\n').encode());vv=redtext(ss,places)
    for j,rr in enumerate(vv):parts[j].append(rr)
   for j in range(len(parts)):v[j].append(parts[j]);assert len(parts[j])==len(k)
  for j in range(2):ar[j].append(v[j])
 print('exact matched row',c,'partner degrees',(dg(ns),dg(ds)), 'original fifth-pencil constant z-degrees',dsout,'then decrease by one for each of four tau coefficients','exact coefficient digest',dig.hexdigest(),flush=True)
 return ar
places=rootplaces()
