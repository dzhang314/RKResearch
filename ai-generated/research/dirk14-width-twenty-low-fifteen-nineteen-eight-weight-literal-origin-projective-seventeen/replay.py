#!/usr/bin/env python3
"""Exact residue tests for the weighted literal origin, including pure J6."""
from flint import fq_default_ctx, fq_default_poly_ctx, nmod_mat, fmpz_mod_poly_ctx
from itertools import combinations, permutations
from math import prod,comb
import heapq
import sys

def leg(n):return [(-1)**(n+j)*comb(n,j)*comb(n+j,j) for j in range(n+1)]
def jac(n):return [(a+b)//2 for a,b in zip(leg(n)[1:]+[0],leg(n+1)[1:])]
J6,J7=jac(6),jac(7)
DIRECT=False

def integer_primitive_identity():
    # lcm clears the 1..8 primitiving denominators and 90,45,6.
    scale=2520
    q=[0,0]+[scale*c//(2+i) for i,c in enumerate(J6)]
    rhs=[0]*(len(J7)+1)
    for i,c in enumerate(J6):
        rhs[i+1]+=scale*4//45*c
        rhs[i+2]-=scale//6*c
    for i,c in enumerate(J7):rhs[i+1]+=scale*7//90*c
    assert q==rhs

def det(rows):
 if len(rows)==1:return rows[0][0]
 return sum((-1)**i*a*det([r[:i]+r[i+1:] for r in rows[1:]]) for i,a in enumerate(rows[0]) if a!=0)
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def cross(a,b):return [a[i]*b[j]-a[j]*b[i] for i,j in ((1,2),(2,0),(0,1))]

class BP:
 def __init__(self,F,s):
  self.F=F
  self.d=s if isinstance(s,dict) else ({(0,0):F(s) if isinstance(s,int) else s} if s!=0 else {})
 def conv(self,s):return s if isinstance(s,BP) else BP(self.F,s)
 def __eq__(self,s):return self.d==self.conv(s).d
 def __bool__(self):return bool(self.d)
 def __add__(self,s):
  s=self.conv(s);d=self.d.copy()
  for k,x in s.d.items():
   v=d.get(k,0)+x
   if v!=0:d[k]=v
   elif k in d:del d[k]
  return BP(self.F,d)
 __radd__=__add__
 def __neg__(self):return BP(self.F,{k:-a for k,a in self.d.items()})
 def __sub__(self,s):return self+-self.conv(s)
 def __rsub__(self,s):return self.conv(s)+-self
 def __mul__(self,s):
  s=self.conv(s);d={}
  for (i,j),a in self.d.items():
   for (k,l),b in s.d.items():
    z=(i+k,j+l);v=d.get(z,0)+a*b
    if v!=0:d[z]=v
    elif z in d:del d[z]
  return BP(self.F,d)
 __rmul__=__mul__
 def __repr__(self):return repr(self.d)
 def degree(self):return max((i+j for i,j in self.d),default=-1)

def unit_direct(F,fs):
 # Buchberger over the residue extension itself, independent of block RREF.
 order=lambda ij:(sum(ij),ij[0])
 lead=lambda f:max(f.d,key=order)
 def scaled(f,c,t=(0,0)):
  return BP(F,{(i+t[0],j+t[1]):c*a for (i,j),a in f.d.items()})
 def remainder(f,gbs):
  h=BP(F,0)
  while f:
   ij=lead(f);c=f.d[ij]
   for m,g in gbs.items():
    if all(a>=b for a,b in zip(ij,m)):
     f=f-scaled(g,c,(ij[0]-m[0],ij[1]-m[1]))
     break
   else:
    u=BP(F,{ij:c})
    h=h+u
    f=f-u
  return h
 gbs={}; work=[]
 def insert(f):
  h=remainder(f,gbs)
  if not h:return False
  ij=lead(h)
  if ij==(0,0):return True
  h=scaled(h,1/h.d[ij])
  for m in gbs:
   if all(min(a,b)==0 for a,b in zip(ij,m)):continue
   k=(max(ij[0],m[0]),max(ij[1],m[1]))
   heapq.heappush(work,(sum(k),k,ij,m))
  gbs[ij]=h
  return False
 for f in fs:
  if insert(f):return True
 n=0
 while work:
  n+=1
  if n>12000:return False
  _,k,ij,m=heapq.heappop(work)
  g=scaled(gbs[ij],F(1),(k[0]-ij[0],k[1]-ij[1]))
  h=scaled(gbs[m],F(1),(k[0]-m[0],k[1]-m[1]))
  if insert(g-h):return True
 return False

def unit(F,p,m,fs,cap=13):
 if DIRECT:return unit_direct(F,fs)
 live=[f for f in fs if f]
 if not live:return False
 if any(f.degree()==0 for f in live):return True
 mons=[(i,n-i) for n in range(cap,-1,-1) for i in range(n,-1,-1)]
 ind={k:i*m for i,k in enumerate(mons)}
 basis=[F.gen()**i for i in range(m)]
 trs={}
 cols=m*len(mons)
 rows=[]
 for f in live:
  if f.degree()>cap:continue
  coeffs=[]
  for (i,j),a in f.d.items():
   t=tuple(a.to_list())
   if t not in trs:
    trs[t]=[(a*b).to_list() for b in basis]
    assert all(len(v)==m for v in trs[t])
   coeffs.append((i,j,trs[t]))
  for n in range(cap-f.degree()+1):
   for k in range(n+1):
    block=[[0]*cols for r in range(m)]
    for i,j,z in coeffs:
     c=ind[(i+k,j+n-k)]
     for r,h in enumerate(z):block[r][c:c+m]=h
    rows.extend(block)
 if not rows:return False
 red,rank=nmod_mat(rows,p).rref()
 return rank and not any(red[rank-1,i]!=0 for i in range(cols-m))

def evalrole(F,p,m,rs,v,do_regular=True,cutoff=13,boundary=False):
 R=fq_default_poly_ctx(F)
 Z=R([0,1])
 one,zero=F(1),F(0)
 def prim(q,r):return sum(a*r**(j+1)/F(j+1) for j,a in enumerate(q.coeffs()))
 def card(i,nodes):
  w=prod(R([-x,one]) for x in nodes if x!=i)
  return w/w(i)
 def basis(a):
  f=[];g=[]
  for r in a:
   c=card(r,(zero,*a))
   w=2*c.derivative()(r)
   f.append((c*c*R([1+w*r,-w])).derivative())
   g.append((c*c*R([r,-one])).derivative())
  return f,g
 def scalar(h,vals):
  rows=[[a,r*a,r*r*a,vv,b] for a,r,vv,b in zip(h,rs,v,vals)]
  e=rs[4]
  return det(rows+[[1,e,e*e,0,0]]),det(rows+[[0,0,0,v[4],vals[4]]])
 a,t,u,d,e=rs
 P=prod(R([-r,one]) for r in (zero,a,t,u,d,e))
 JP=[[prim(probe,r) for r in rs] for probe in (P,Z*P)]
 if boundary:
  jj7=R(J7)
  q6=R(J6)/F(J6[-1])
  U=-Z*Z/F(6)+Z*F(4)/F(45)
  JP[1]=[prim(Z*(jj7-F(J7[-1])*Z*q6),r)-U(r)*jj7(r) for r in rs]
 def R5(h):
  A,B=scalar(h,JP[0]);C,D=scalar(h,JP[1])
  return A*D-C*B
 # The first two live labels in the early-dead branch are a,u.
 _,mm=basis((a,t,u))
 G=prod(R([-r,one]) for r in (zero,a,t,u))
 ell=[prim(Z**i*G,t) for i in range(3)]
 ph=G*R([-ell[1],ell[0]])
 ps=G*R([-ell[2],zero,ell[0]])
 fa,fu=prim(ph,a),prim(ph,u);ga,gu=prim(ps,a),prim(ps,u)
 F0,H0,ja,jb=ph(d),ps(d),prim(ph,d),prim(ps,d)
 U=(Z*fa*(u-d)+fu*(d-a))/(u-a)
 V=(Z*ga*(u-d)+gu*(d-a))/(u-a)
 N=F0*jb-H0*ja
 D=F0*V-H0*U
 X=ja*V-jb*U
 p0=mm[0](d)+mm[2](d)*Z
 Jp0=prim(mm[0],d)+prim(mm[2],d)*Z
 ER=X*(p0*D+Z*N)-Jp0*D*D
 pair=[]
 for JPj in JP:
  rows=[[one,a,a*a,v[0],JPj[0]],
        [zero,zero,zero,v[1],JPj[1]],
        [Z,u*Z,u*u*Z,v[2],JPj[2]],
        [Z*N,d*Z*N,d*d*Z*N,D*v[3],D*JPj[3]]]
  pair.append((det(rows+[[one,e,e*e,zero,zero]]),det(rows+[[zero,zero,zero,v[4],JPj[4]]])))
 Q=pair[0][0]*pair[1][1]-pair[1][0]*pair[0][1]
 reduced,rem=divmod(R(Q),Z**3)
 early=rem.is_zero() and ER.degree()==3 and ER.gcd(reduced).degree()==0

 # Restore names used by the all-live check.
 first=(a,t,u);ff,mm=basis(first)
 f=[r(d) for r in ff]
 j=[prim(r,d) for r in ff]
 pc=[r(d) for r in mm]
 jc=[prim(r,d) for r in mm]
 l=[(r-d)*q for r,q in zip(first,f)]
 it=[(r-d)*q for r,q in zip(first,j)]
 pole=cross(f,l); sing=cross(l,it)
 if all(x==0 for x in pole) or all(x==0 for x in sing):return early,False,False,False
 poleok=R5([*pole,-dot(pole,pc)])!=0
 sg=(dot(sing,j)-Z)*(dot(sing,pc)+Z)-dot(sing,jc)*dot(sing,f)
 singok=sg.gcd(R(R5([*sing,Z]))).degree()==0
 if not (poleok and singok):return early,False,False,False
 k=next(k for k in range(3) if l[k]!=0)
 i,jj=[w for w in range(3) if w!=k]
 def heads(a,b):
  h=[None]*3
  h[i],h[jj]=a,b
  h[k]=(one-l[i]*a-l[jj]*b)/l[k] if not isinstance(a,BP) else (one-l[i]*a-l[jj]*b)*(one/l[k])
  return h
 def fourth(h):
  F=dot(h,f); I=dot(h,it)
  H=dot(h,j)-I*F
  Y=dot(h,pc)+H
  return F,H,Y,I*Y-dot(h,jc)
 for r in (zero,*first):
  target=one/(r-d)-f[k]/l[k]
  z1,z2=f[i]-f[k]*l[i]/l[k],f[jj]-f[k]*l[jj]/l[k]
  if z1==0 and z2==0:
   if target!=0:continue
   return early,False,False,False
  h=heads(Z,(target-z1*Z)/z2) if z2!=0 else heads(target/z1,Z)
  Ffix,H,Y,Q4=fourth(h)
  if R(Q4).is_zero() or R(Q4).gcd(R(R5(h+[H]))).degree()!=0:return early,False,False,False
 if not do_regular:return early,True,False,False

 x=BP(F,{(1,0):one});y=BP(F,{(0,1):one})
 h=heads(x,y)
 F0,H,Y,Q4=fourth(h)
 Hh=h+[H]
 T0,B0=scalar(Hh,JP[0]);T1,B1=scalar(Hh,JP[1])
 Q5=T0*B1-T1*B0
 phie=dot(h,[f(e) for f in ff])
 Jphie=dot(h,[prim(f,e) for f in ff])
 chi=dot(h,[(r-d)*f(e) for r,f in zip(first,ff)])
 Jchi=dot(h,[(r-d)*prim(f,e) for r,f in zip(first,ff)])
 Xi,JXi=phie-F0*chi,Jphie-F0*Jchi
 W=1-F0*(e-d)
 Me=dot(h,[f(e) for f in mm])-Y*chi
 JMe=dot(h,[prim(f,e) for f in mm])-Y*Jchi
 cs=(JXi*Me-Xi*JMe,JXi-W*Me-Xi*Y*(e-d),-W)
 def elim(A,B,cs):return cs[0]*A*A-cs[1]*A*B+cs[2]*B*B
 E0,E1=elim(T0,B0,cs),elim(T1,B1,cs)
 no=unit(F,p,m,[Q4,Q5,E0,E1],cap=cutoff)
 cards=[card(r,(zero,*rs)) for r in rs]
 mats=[[[prim(c if not k else Z*c,r) for c in cards] for r in rs] for k in range(2)]
 def mark(mat):
  ys=[]
  for y in (zero,one,-one):
   hh=Hh+[y]
   rows=[[h,h*r,h*r*r,vv,-dot(q,hh)] for h,r,vv,q in zip(hh,rs,v,mat)]
   ys.append(det(rows))
  return elim(T0,B0,(ys[0],(ys[1]-ys[2])*(one/2),(ys[1]+ys[2])*(one/2)-ys[0]))
 A,B=map(mark,mats)
 gc=d*F0+1
 Delta=det([[h,r*h,r*r*h,vv] for r,h,vv in zip(rs,Hh,v)])
 aff=lambda a,b:(b-a)*B0-a*T0
 minors=[]
 for cs0 in combinations(range(5),4):
  ds=[]
  for y in (zero,one):
   hv=Hh+[y]
   ds.append(det([[hv[i]*(F0*rs[i]-gc),hv[i]*rs[i]*(F0*rs[i]-gc),v[i],JP[0][i]] for i in cs0]))
  minors.append(aff(*ds))
 for k,mat in enumerate(mats):
  ds=[]
  for y in (zero,one):
   hv=Hh+[y]
   Rr=[[h,r*h,r*r*h,vv,-dot(q,hv)] for r,h,vv,q in zip(rs,Hh,v,mat)]
   ds.append(det(Rr+[[F0*F0,F0*gc,gc*gc,zero,-Y*(F0 if k==0 else gc)]]))
  minors.append(aff(*ds))
 mask=unit(F,p,m,[Q4,Q5,F0*B-gc*A,Xi*A+Delta*E0,*minors],cap=cutoff+5)
 return early,True,no,mask

DATA=[
[0,4,[3,10,7,0,1],[[16,0,0,0],[10,4,13,15],[14,13,14,13],[13,13,15,9],[5,6,0,7]]],
[1,10,[3,12,9,5,6,13,0,0,0,0,1],[[14,14,10,3,3,11,16,16,3,0],[4,11,13,3,16,2,12,12,16,13],[0,6,11,13,3,13,7,15,10,13],[10,14,7,4,7,6,10,3,16,9],[4,12,3,3,1,0,16,14,5,8]]],
[2,5,[14,1,0,0,0,1],[[7,0,0,0,0],[2,0,0,0,0],[15,7,16,13,10],[15,15,14,3,10],[4,6,10,11,9]]],
[3,4,[3,10,7,0,1],[[9,0,0,0],[9,12,7,16],[7,14,15,12],[1,14,3,10],[0,3,14,7]]],
[4,4,[3,10,7,0,1],[[11,0,0,0],[4,4,13,15],[13,10,12,9],[14,13,16,5],[8,3,11,2]]],
[5,6,[3,3,10,0,2,0,1],[[14,0,0,0,0,0],[15,14,5,15,7,10],[10,14,6,7,9,8],[4,10,13,16,8,7],[16,10,10,11,2,5]]],
[6,6,[3,3,10,0,2,0,1],[[12,1,3,8,15,15],[16,3,8,4,13,15],[9,13,7,7,5,8],[12,16,12,12,7,7],[5,5,8,13,5,5]]],
[7,4,[3,10,7,0,1],[[15,0,0,0],[0,2,9,0],[5,15,8,0],[5,6,11,14],[7,9,9,10]]],
[8,12,[3,9,14,6,13,14,14,4,1,0,0,0,1],[[1,4,5,10,4,14,15,7,1,4,2,16],[10,3,6,9,8,15,8,12,3,14,6,15],[15,11,14,15,1,2,16,5,8,6,4,13],[8,9,8,7,13,5,8,15,15,6,3,3],[4,1,2,11,15,5,12,8,6,9,5,2]]],
[9,6,[3,3,10,0,2,0,1],[[8,0,0,0,0,0],[0,1,10,9,15,13],[13,8,2,14,12,12],[4,6,1,15,3,12],[1,16,12,0,4,8]]],
[10,10,[3,12,9,5,6,13,0,0,0,0,1],[[16,8,3,5,10,4,4,12,5,16],[16,14,15,10,8,1,6,6,8,15],[11,3,5,9,7,6,14,9,3,10],[10,14,3,0,15,9,0,10,1,10],[14,4,7,8,15,8,3,13,1,9]]],
[11,6,[3,3,10,0,2,0,1],[[10,0,0,0,0,0],[2,1,3,8,9,0],[16,12,6,15,7,0],[1,0,6,6,3,15],[8,4,12,0,1,8]]],
[12,7,[14,12,0,0,0,0,0,1],[[10,13,3,0,16,5,10],[7,10,12,14,11,5,9],[12,10,0,9,13,8,5],[9,10,11,9,1,13,4],[6,7,1,2,15,10,3]]],
[13,3,[14,1,0,1],[[4,0,0],[12,0,16],[8,10,10],[14,10,9],[1,7,8]]],
[14,7,[14,12,0,0,0,0,0,1],[[0,10,16,12,12,0,0],[0,2,0,15,13,12,0],[14,14,10,15,0,8,16],[5,15,14,7,5,13,13],[5,14,12,10,2,7,13]]],
[15,3,[14,1,0,1],[[3,0,0],[6,15,16],[6,10,16],[15,1,16],[8,2,14]]],
[16,2,[3,16,1],[[13,0],[12,0],[6,0],[1,0],[5,0]]],
[17,4,[3,10,7,0,1],[[14,12,5,11],[14,1,13,6],[1,5,12,6],[1,3,16,4],[12,13,7,4]]]
]

if __name__=="__main__":
 DIRECT=(sys.argv[1:]==["direct"])
 assert not sys.argv[1:] or DIRECT
 integer_primitive_identity()
 p=17
 rows=DATA
 assert [t for t,*_ in rows]==list(range(p+1))
 for t,m,mod,points in rows:
  M=fmpz_mod_poly_ctx(p)(mod)
  assert M.degree()==m and M.is_monic() and M.is_irreducible()
  F=fq_default_ctx(modulus=M,var="z",fq_type="FQ_NMOD")
  R=fq_default_poly_ctx(F)
  boundary=t==p
  f=R(J6) if boundary else R(J7)+t*R(J6)
  assert f.degree()==(6 if boundary else 7)
  if boundary:assert f[0]!=0 and f.gcd(f.derivative()).degree()==0
  rs=list(map(F,points))
  assert len(rs)==5
  assert all(r!=0 and f(r)==0 for r in rs)
  assert all(x!=y for x,y in combinations(rs,2))
  v=[r*R(J7 if boundary else J6)(r) for r in rs]
  assert all(x!=0 for x in v)
  ans=evalrole(F,p,m,rs,v,cutoff=13,boundary=boundary)
  # At residue -1 the early-dead and all-live proof branches use different roles.
  if t==16:
   swap=lambda z:[*z[:3],z[4],z[3]]
   early=evalrole(F,p,m,swap(rs),swap(v),do_regular=False)[0]
   ans=(early,*ans[1:])
  assert all(ans),(t,m,ans)
  print(f"F_{{17^{m}}}, residue {t if not boundary else 'infinity'}: early-dead, pole/singular, fixed, uncompleted and free masked fifth.",flush=True)
