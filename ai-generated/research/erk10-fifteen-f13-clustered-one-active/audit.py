#!/usr/bin/env python3
"""Exactly one live u label: true D3/D4 quotient response and full finite construction."""
from importlib.util import spec_from_file_location,module_from_spec
from itertools import product
from collections import Counter
from pathlib import Path
import json,sys
sys.path.insert(0,sys.argv[1])
import contacts13 as M
P=M.P;F,I,V,W,p=P.F,P.I,P.V,P.W,P.p
C=Counter()
ALL=M.all_codes()

def indep(Vec,n):
 piv={}
 for r in Vec:
  r=list(r)
  for k,b in sorted(piv.items()):
   if r[k]:r=[(x-r[k]*y)%p for x,y in zip(r,b)]
  k=next((j for j in range(n)if r[j]),None)
  if k is not None:
   piv[k]=[x*I(r[k])%p for x in r]
 return list(piv.values())

def allsol(base,ker):
 if not ker:
  yield tuple(base);return
 n=len(base)
 for x in product(range(p),repeat=len(ker)):
  yield tuple((b+sum(r[i]*v for r,v in zip(ker,x)))%p for i,b in enumerate(base))

def score(y,qr):
 s=P.affine([[1]*len(qr),*zip(*qr)],[W[y],0,0,0],len(qr))
 if s is None:return []
 return [r for r in allsol(*s)if all(r)]

def cut(A,y,info):
 WS=score(y,[d[0]for d in info])
 if not WS:return 0
 h=indep((k for _,_,K in info for k in K),2)
 if len(h)==2:return A
 B=0;f=I(M.G[y])
 for ws in WS:
  a,b=(sum(w*r[1][i]for w,r in zip(ws,info))*f%p for i in (0,1))
  if not h:B|=1<<M.point(a,b)
  else:
   u,v=h[0]
   for j in range(p):B|=1<<M.point(a+j*u,b+j*v)
 return A&B

def dotB(v,y,r):
 return F.dot(v,[pow(z,4,p)for z in y]),F.dot(v,r)

def model(y,q,v):
 return [1,y,y*y%p,y**3%p,q,v]

def specs(a,b,e,d,j):
 beta=(-2+4*b*I(3*a))%p
 zeta=(b*b*I(a)-2*a)%p
 def rhs(y,q,v,r):
  return [y,(y*y*I(2)+q)%p,(y**3*I(3)+2*a*I(3)*q+beta*v)%p,
    (y**4*I(4)+a*a*I(2)*q+zeta*v+j*r)%p,v,d*r%p]
 return rhs

def states(A,idx,y,rhs,fa,b,e,rep):
 Z=rhs(y,0,0,0)
 var=[]
 if fa:var.append((1,0,0))
 if rep:
  if e:var.append((0,1,(y-b)%p))
  else:
   if y==b:var.append((0,1,0))
   var.append((0,0,1))
 if not var:
  s=P.affine(A,Z,idx)
  if s:yield (0,0,0),s
  return
 cols=[rhs(y,*v)for v in var]
 J=[list(r)+[(v-col[k])%p for col in cols]for k,(r,v)in enumerate(zip(A,Z))]
 s=P.affine(J,Z,idx+len(var))
 if s is None:return
 base,ker=s
 xs=base[idx:];ks=indep([v[idx:]for v in ker],len(var))
 for z in allsol(xs,ks):
  out=tuple(sum(a*b for a,b in zip(z,vs))%p for vs in zip(*var))
  rate=P.affine(A,rhs(y,*out),idx)
  assert rate is not None
  yield out,rate

def unset_states(A,idx,y,a,b,rep):
 # Pay every lower-grade response, and read the actual direction at its first nonzero row.
 beta=(-2+4*b*I(3*a))%p
 zeta=(b*b*I(a)-2*a)%p
 def rhs(q,v,j,d):
  return [y,(y*y*I(2)+q)%p,(y**3*I(3)+2*a*I(3)*q+beta*v)%p,
          (y**4*I(4)+a*a*I(2)*q+zeta*v+j)%p,v,d]
 Z=rhs(0,0,0,0)
 uses=([0] if y==a else [])+([1,2,3] if rep else [])
 piv=[rhs(*(int(i==k)for i in range(4)))for k in uses]
 R=[list(r)+[(v-col[k])%p for col in piv]for k,(r,v)in enumerate(zip(A,Z))]
 s=P.affine(R,Z,idx+len(uses))
 if s is None:return
 base,ker=s
 for vals in allsol(base[idx:],indep([r[idx:]for r in ker],len(uses))):
  q,v,j,d=[dict(zip(uses,vals)).get(k,0)for k in range(4)]
  if not any((q,v,j,d)):
   cl=None;w=0
  else:
   v0=((y-b)*v%p,d,j)
   w=next((u for u in v0 if u),0)
   cl=tuple(u*I(w)%p for u in v0)if w else None
  row=P.affine(A,rhs(q,v,j,d),idx)
  assert row is not None
  yield (q,v,w),row,cl

def terminal(y,q,v,r,rhs):
 raise AssertionError(("unexpected full clustered prefix",y,q,v,r))

def counts():
 def build(i,e):
  if i==1:
   yield [e+1]
  else:
   for h in range(e+1):
    for t in build(i-1,e-h):yield [h+1]+t
 return build(5,4)

def run(key=0):
 C.clear()
 done=0
 for put in counts():
  mm=dict(zip(V,put))
  for a,b in product(V,repeat=2):
   if mm[a]<2 or mm[b]<2 or (a==b and mm[a]<3):continue
   qa=-a*a*I(2)%p
   if key==1 and a!=b:continue
   if key==2 and a==b:continue
   for ell in range(1,mm[a]-(a==b)):
    for qb in range(p) if a==b else (0,):
     vb=(-a*I(2)*(b*b*I(2)+qb))%p
     if not vb:continue
     y,q,v,r=[0]+[a]*ell+[b],[0]+[qa]*ell+[qb],[0]*(ell+1)+[vb],[0]*(ell+2)
     ol=((-pow(a,5,p)*I(5))%p,0)
     nb=((a**3*(b*b*I(2)+qb)-pow(b,5,p)*I(5))%p,0)
     dct={z:[]for z in V}
     dct[a]=[((qa,0,0),ol,[])for _ in range(ell)]
     dct[b].append(((qb,vb,0),nb,[]))
     rem={z:mm[z]-y.count(z)for z in V}
     assert rem[a] and rem[b]
     def rec(U,idx,possible,cl):
      C[idx]+=1
      if idx==10:
       if cl is None:return
       return terminal(y,q,v,r,specs(a,b,*cl))
      for z in rem:
       if not rem[z]:continue
       if cl is None:
        opts=unset_states(U,idx,z,a,b,mm[z]>1)
       else:
        opt=states(U,idx,z,specs(a,b,*cl),a==z,b,cl[0],mm[z]>1)
        opts=((u,v,cl)for u,v in opt)
       for (qt,vt,rt),sol,cl1 in opts:
        fx,fr=dotB(sol[0],y,r)
        sr=((qt,vt,rt),((fx-pow(z,5,p)*I(5))%p,fr),[dotB(s,y,r)for s in sol[1]])
        y.append(z);q.append(qt);v.append(vt);r.append(rt);dct[z].append(sr);rem[z]-=1
        B=possible if rem[z] else cut(possible,z,dct[z])
        if B and rec([list(u)+[t]for u,t in zip(U,model(z,qt,vt))],idx+1,B,cl1):return True
        y.pop();q.pop();v.pop();r.pop();dct[z].pop();rem[z]+=1
     L=list(zip(*(model(z,t,u)for z,t,u in zip(y,q,v))))
     if rec(L,len(y),ALL,None):
      print('positive',put,a,b,ell,dict(C),flush=True);return
   done+=1
   if done%40==0:print('progress',done,dict(C),flush=True)
 print('complete',key,done,dict(C),flush=True)
if __name__=="__main__":
 run(int(sys.argv[2]) if len(sys.argv)>2 else 0)
