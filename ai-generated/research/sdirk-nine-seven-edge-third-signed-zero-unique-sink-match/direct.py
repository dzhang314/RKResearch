"""Literal five-individual-mass solves, then interpolate every four-row and rank-one determinant."""
from pathlib import Path
import itertools,importlib.util,json
from flint import nmod_poly as PP,fmpz_mod_ctx as NC
here=Path(__file__).resolve().parent;pre=here.parent/'sdirk-nine-seven-edge-third-signed-zero-sink-matches'
s=importlib.util.spec_from_file_location('short_lit',pre/'direct.py');lit=importlib.util.module_from_spec(s);s.loader.exec_module(lit)
add,prod,scale,ev,solve,fac=lit.add,lit.prod,lit.sc,lit.ev,lit.solve,lit.fac
def determinant(A):
 if not A:return 1
 return sum(((-1)**j*v*determinant([row[:j]+row[j+1:]for row in A[1:]])for j,v in enumerate(A[0])),0)
def segres(R):
 v=[(-1)**j*determinant([row[:j]+row[j+1:]for row in R])for j in range(4)]
 return v[0]*v[3]-v[1]*v[2]
def allminors(rows):
 return [determinant([rows[i]for i in j])for j in itertools.combinations(range(len(rows)),4)]+[segres([rows[i]for i in j])for j in itertools.combinations(range(len(rows)),3)]
class World:
 def __init__(self,p,q,u,reverse):
  self.p=p;self.k=k=NC(p);self.q=q=k(q);self.u=u=k(u);self.e=e=k(1);self.o=o=k(0);self.rev=reverse;self.c=3*q;self.I=7*q;T=7*q+2
  def J(f):
   a=[o]+[v/k(i+1)for i,v in enumerate(f)];a[0]=-ev(a,-e);return a
  def calc(f,j):
   for _ in range(j):f=add(J(f),scale(f,-e))
   return f
  mono=[[o]*j+[e]for j in range(9)];self.mm=[[ev(J(calc(f,j)),T-1)/T for f in mono]for j in range(8)];self.L=[calc([e],j)for j in range(5)];self.zz=[o,e]
 def m(self,j,f):return sum((v*t for v,t in zip(self.mm[j],f)),self.o)
 def h(self,x,y):
  q,u,c,e,z,M,L,Z=self.q,self.u,self.c,self.e,self.o,self.m,self.L,self.zz
  H=[2-u,u,y,x]if self.rev else [u,2-u,x,y];base=fac(H,e);P=prod([-c,e],L[3]);w=M(4,base)/M(7,[e]);k0=add(base,scale(L[3],-w))
  a,b=solve([[M(3,prod(f,v))for v in (P,L[4])]for f in ([e],Z)],[-M(3,prod(f,k0))for f in ([e],Z)])
  K=add(add(k0,scale(P,a)),scale(L[4],b));D=M(2,prod(Z,K));Y=M(2,prod(prod(Z,Z),K))
  def tail(t):
   S=[t,-Y,D];B=solve([[M(3,prod(f,v))for v in ([e],Z)]for f in (L[4],P)],[M(2,prod(f,S))for f in (L[4],P)])
   return S,B
  return H,base,w,D,Y,tail
 def old(self,x,y,kind):
  H,base,w,D,Y,tail=self.h(x,y);c,e,I,z,M,L=self.c,self.e,self.I,self.o,self.m,self.L
  H=H+[c];U=ev(base,c)
  if not w or not U or len(set(map(int,H)))!=5:raise ArithmeticError
  if kind=='45'and I in H:raise ArithmeticError
  F3=[z]*4+[U/w];idx=[H.index(h)for h in (self.u,2-self.u,x,y,c)]
  f=[[z]*j+[e]for j in range(4)];mat=[[ev(Zv,h)for h in H]for Zv in f]+[F3];sc=[U*ev(fac(H[:j]+H[j+1:4],e),h)if j<4 else U for j,h in enumerate(H)]
  def read(t,E):
   S,B=tail(t);Q=f+[L[3]]
   A=solve(mat,[M(3,prod(E,Zv))for Zv in Q]);d=solve(mat,[M(2,prod(S,Zv))-M(3,prod(B,Zv))for Zv in Q]);out=[]
   for j,h in enumerate(H):
    W=ev(B,h)*A[j]+ev(E,h)*d[j];l=I-h;ll=ev(L[2],l)
    V=3*ll*ev(S,h)*A[j]+(2*l-(l-4)*ll)*W
    out.append(tuple(sc[j]*s for s in (A[j],W,4*(F3[j]-ev(L[3],h))*W,-V)))
   return [out[j]for j in idx]
  return read,I*(Y-D*I)
 def trace(self,kind,t,s):
  I,e,o=self.I,self.e,self.o;x,y=(t,s-t)if kind=='45'else (I,t);read,tau=self.old(x,y,kind)
  if kind=='45':
   def at(r):
    out=read(tau,fac([I,r],e));return [(c/(h-I),d/(h-I))for (_,_,c,d),h in zip(out,(self.u,2-self.u,x,y,self.c))]
   A,B=at(o),at(e)
   # full 5-row order: itertools.combinations rather than deleted row.
   Z=[[a,c-a,b,d-b]for(a,b),(c,d)in zip(A,B)];return allminors(Z)
  ix=(0,1,3,4)
  if kind=='24':
   a=read(o,fac([I,o],e))[2][0];a1=read(o,fac([I,e],e))[2][0];E=prod([-I,e],[a,a1-a])
   Z0,Z1=read(o,E),read(e,E);Z=[[Z0[j][2],Z1[j][2]-Z0[j][2],Z0[j][3],Z1[j][3]-Z0[j][3]]for j in ix]
   return [determinant(Z)]+[segres(Z[:j]+Z[j+1:])for j in range(4)]
  Z=[read(tau,E)for E in ([e],[o,e],[o,o,e])];W=[z[2][1]for z in Z];rows=[[r[j][k]for k in (2,3)for r in Z]for j in ix]
  fs=[]
  for k in range(3):
   U=[[W[k]*r[j+n]-W[j]*r[k+n]for n in (0,3)for j in range(3)if j!=k]for r in rows]
   fs+=[determinant(U)]+[segres(U[:j]+U[j+1:])for j in range(4)]
  return fs
 def fixedsum(self):
  def B(u):
   H,U,w,D,Y,tail=self.h(self.I,u);return ev(tail(self.I*(Y-D*self.I))[1],self.I)
  a,b=B(self.k(-4)),B(self.k(3));assert a!=b;return self.I+(-4*b-3*a)/(b-a)
def interpol(xx,aa,p):
 f=PP([],p);U=PP([1],p);t=PP([0,1],p)
 for x,a in zip(xx,aa):f+=U*((a-int(f(x)))*pow(int(U(x)),-1,p)%p);U*=t-x
 return f
def check(p,q,u):
 control=json.loads((here/'controls.json').read_text())[str(p)];Z=World(p,q,u,False);Y=World(p,q,u,True);s=Z.fixedsum();assert Y.fixedsum()==s;var=PP([0,1],p)
 for j,(key,cap)in enumerate(zip(('45','24','25'),(30,33,42))):
  xx=[];vv=[]
  for k in range(p):
   try:val=Z.trace(key,Z.k(k),s)
   except ArithmeticError:continue
   if len(xx)<2:assert val==Y.trace(key,Z.k(k),s)
   xx.append(k);vv.append(list(map(int,val)))
   if len(xx)==cap+2:break
  assert len(xx)==cap+2;G=[interpol(xx[:-1],list(row[:-1]),p)for row in zip(*vv)];assert [int(f(xx[-1]))for f in G]==vv[-1]
  H=((var-3*q)*(int(s)-var-3*q))**3 if key=='45' else (var-3*q)**7;Q=[divmod(f,H)for f in G];assert all(not a for _,a in Q);Q=[v for v,_ in Q]
  A=control[j];T=A['t'];g=sum((v*pow(T,m,p)for m,v in enumerate(Q[1:])),PP([],p))
  assert Q[0]==PP(A['f'],p)and g==PP(A['g'],p)and Q[0].gcd(g).is_one()
  print(p,key,len(xx),'literal calibrations, full four-row and decomposable determinants, exact divided Bezout input and spare interpolation sample')
if __name__=='__main__':
 for q in ((233,85,86),(1009,277,440)):check(*q)
