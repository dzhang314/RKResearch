"""Exact ERK12 U1 clean-pivot quotient tests, sharing the pinned U0 clock bank."""
import ast
from hashlib import sha256
from math import prod
from pathlib import Path
import sys

import sympy as sp


def clock_banks(path):
 source=Path(path).read_bytes()
 assert sha256(source).hexdigest()=="529b956fa6e1d19544143b31dd353df131154609f57f811517024c77efa1491d"
 both,tail=[],[]

 class Capture(ast.NodeTransformer):
  counts=[0,0]
  in_probe=False
  def visit_FunctionDef(self,node):
   if node.name!="probe":return node
   assert not self.in_probe
   self.in_probe=True
   out=self.generic_visit(node)
   self.in_probe=False
   return out
  def visit_Assign(self,node):
   if not any(isinstance(t,ast.Name) and t.id=="Q3" for t in node.targets):return node
   self.counts[int(not self.in_probe)]+=1
   call=("_capture_both(a,c,d,u,t,e,Q2,Q3)" if self.in_probe
         else "_capture_tail(a,c,d,u,t,z,Q3)")
   return [node,ast.copy_location(ast.parse(call).body[0],node)]

 tree=Capture()
 captured=tree.visit(ast.parse(source))
 assert tree.counts==[1,1]
 ns={"_capture_both":lambda *r:both.append(r),"_capture_tail":lambda *r:tail.append(r)}
 exec(compile(ast.fix_missing_locations(captured),str(path),"exec"),ns)
 assert (len(both),len(tail))==(30,60)
 return ns["p"],ns["Z"],ns["roots"],both,tail


def run(p,Y,ro,both,tail):
 def P(a):return sp.Poly(a,Y,modulus=p)
 def inv(z):return pow(int(z)%p,-1,p)
 J0=[0,0]+[inv(k)*c%p for k,c in enumerate([-1,20,-120,300,-330,132],2)]
 lam={y:sum(c*(1-y)**i for i,c in enumerate(J0))%p for y in ro}
 beta={y:inv(lam[y]*prod(y-z for z in ro if z!=y)) for y in ro}
 def det(A):
  A=[list(r) for r in A];d=1
  for j in range(len(A)):
   i=next((i for i in range(j,len(A)) if A[i][j]%p),None)
   if i is None:return 0
   if i!=j:A[i],A[j]=A[j],A[i];d=-d
   d=d*A[j][j]%p;iv=inv(A[j][j])
   for i in range(j+1,len(A)):
    w=A[i][j]*iv%p
    A[i]=[(t-w*r)%p for t,r in zip(A[i],A[j])]
  return d%p

 def tests(a,e,roles,Q2,Q3,fixed=None):
  G=P(132*(1-Y)*prod(Y-r for r in roles))
  pi4=P(prod(Y-r for r in roles))
  invG=sp.invert(G,Q3)
  assert Q3.degree()==3 and Q3.LC()==1
  nz=3
  nx=2 if fixed is None else 1
  if fixed is None:assert Q2.degree()==2 and Q2.LC()==1
  q2=[int(Q2.nth(i))%p for i in range(nx)] if fixed is None else []
  q3=[int(Q3.nth(i))%p for i in range(nz)]
  size=nx*nz
  def basis(k):return tuple(int(i==k) for i in range(size))
  def const(z):return (int(z)%p,)+(0,)*(size-1)
  def add(a,b):return tuple((s+t)%p for s,t in zip(a,b))
  def sub(a,b):return tuple((s-t)%p for s,t in zip(a,b))
  def sc(a,b):return tuple(int(b)*t%p for t in a)
  def mul(a,b):
   m=[[0]*(2*nz-1) for i in range(2*nx-1)]
   for i in range(nx):
    for j in range(nz):
     for k in range(nx):
      for l in range(nz):m[i+k][j+l]=(m[i+k][j+l]+a[i*nz+j]*b[k*nz+l])%p
   if fixed is None:
    for j in range(2*nz-1):
     for k in range(nx):m[k][j]=(m[k][j]-m[2][j]*q2[k])%p
   for i in range(nx):
    for j in range(2*nz-2,nz-1,-1):
     for l in range(nz):m[i][j-nz+l]=(m[i][j-nz+l]-m[i][j]*q3[l])%p
   return tuple(m[i][j] for i in range(nx) for j in range(nz))
  def norm(a):
   return det(list(zip(*(mul(a,basis(k)) for k in range(size)))))
  def va(a,b):
   return [add(a[i] if i<len(a) else const(0),b[i] if i<len(b) else const(0)) for i in range(max(len(a),len(b)))]
  def vm(a,b):
   z=[const(0)]*(len(a)+len(b)-1)
   for i,c in enumerate(a):
    for j,d in enumerate(b):z[i+j]=add(z[i+j],mul(c,d))
   return z
  def vs(a,k):return [mul(t,k) for t in a]
  def ev(f,t):
   z=const(0)
   for w in reversed(f):z=add(mul(z,t),w)
   return z
  def conv(poly):return [const(poly.nth(i)) for i in range(poly.degree()+1)]
  def JM(f):
   a=[sc(z,inv(i+1)) for i,z in enumerate(f)]
   return [sumv(a)]+[sc(z,-1) for z in a]
  def sumv(a):
   z=const(0)
   for t in a:z=add(z,t)
   return z
  def red(f):
   f=f.copy()
   for j in range(len(f)-1,2,-1):
    for k in range(3):f[j-3+k]=sub(f[j-3+k],sc(f[j],q3[k]))
   return f[:3]
  z=basis(1)
  if fixed is None:x=basis(nz);y=sub(const(-q2[1]),x)
  else:x,y,UY,UX=map(const,fixed)
  IM=lambda y:y**3*(2*y*y-6*a*y+5*a*a)*inv(240)%p
  Gvals=conv(G);Ginv=conv(invG)
  def advance(P0):
   W=sumv([sc(ev(P0,const(r)),beta[r]*IM(r)) for r in ro])
   eta=sc(W,inv(beta[a]*IM(a)*G.eval(a)))
   Jp=JM(va(P0,vs(Gvals,sc(eta,-1))))
   return Jp,red(vm(Jp,Ginv))
  origin=[const(-1),const(1)]
  H4=vm(conv(Q3),origin)
  Jy,r=advance(vm(H4,[sc(y,-1),const(1)]))
  if fixed is None:
   qv=r[2]
   assert qv[1:3]==qv[4:]==(0,0)
   quiet=det([[qv[0],-q2[0]*qv[3]],[qv[3],qv[0]-q2[1]*qv[3]]])
  else:
   assert r[2][1:]==(0,0)
   quiet=r[2][0]
  coefs=[const(0)]*3
  order=conv(Q3)
  for j in range(2,-1,-1):
   coefs[j]=order[j+1];order[j]=add(order[j],mul(z,coefs[j]))
  assert order[0]==const(0)
  P0=vm(vm(coefs,origin),[sc(y,-1),const(1)])
  Qvals=conv(Q3);pivals=conv(pi4)
  Uy=mul(mul(sub(y,const(e)),sub(x,const(1))),mul(ev(Qvals,x),ev(pivals,x)))
  Ux=sc(mul(mul(sub(x,const(e)),sub(y,const(1))),mul(ev(Qvals,y),ev(pivals,y))),-1)
  if fixed is not None:Uy,Ux=UY,UX
  out=[]
  for PP in (P0,[const(0)]+P0):
   jp,r=advance(PP)
   AX=sub(ev(jp,x),mul(ev(Gvals,x),ev(r,x)))
   AY=sub(ev(jp,y),mul(ev(Gvals,y),ev(r,y)))
   out.append([r[2],add(mul(mul(Uy,sub(z,y)),AY),mul(mul(Ux,sub(z,x)),AX))])
  return quiet,norm(sub(mul(out[0][0],out[1][1]),mul(out[1][0],out[0][1])))


 both_rows,tail_rows=[],[]
 for a,c,d,u,t,e,Q2,Q3 in both:
  pair=tests(a,e,(c,d,u,t),Q2,Q3)
  assert all(pair),(a,c,d,u,t,pair)
  both_rows.append(pair)
 for a,c,d,u,t,r,Q3 in tail:
  e=a*u*t*inv((a-u)*(a-t)+u*t)%p
  hull=P((Y-1)*(Y-d)*(Y-r)*(Y-e)*prod(Y-j for j in (a,c,u,t)))*Q3
  DH=hull.diff()
  L=lambda y:y*(y-a)**2*inv(4)%p
  # The true common clearing; never invert either measured read.
  assert all(DH.eval(j)%p for j in (c,d,r)) and L(c)
  Ud=(- (c-a)*(c-e)*beta[d]*L(d)*DH.eval(d)+beta[c]*L(c)*DH.eval(c)*(d-a)*(d-e))*DH.eval(r)%p
  Ur=beta[c]*L(c)*DH.eval(c)*(r-a)*(r-e)*DH.eval(d)%p
  for x,y,Uy,Ux in ((r,d,Ud,Ur),(d,r,Ur,Ud)):
   pair=tests(a,e,(c,d,u,t),None,Q3,(x,y,Uy,Ux))
   assert all(pair),(a,c,d,u,t,x,y,pair)
   tail_rows.append(pair)
 counts=[len(both_rows),len(tail_rows)]
 products=[[prod(col)%p for col in zip(*rows)] for rows in (both_rows,tail_rows)]
 assert (counts,products)==([30,120],[[131,101],[204,29]])
 print(p,counts,products)


if __name__=="__main__":
 assert len(sys.argv)==2
 run(*clock_banks(sys.argv[1]))
