"""Original-coordinate local intersection and infinity-degree proof. No modular valuation is lifted."""
from pathlib import Path
import sys
sys.dont_write_bytecode=True
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'sdirk-eight-silent-eighth-arithmetic-original-fifth-bound'))
from fifth_primary import *
ctx=one.context()
def swap(f):return ctx.from_dict({(i,j,l,z,k):v for (i,j,k,z,l),v in f.to_dict().items()})
def mred(f):return gd(f,PP)[1]
def atp():
 _,(_,_,_,_,_,_,DD,*_)=geometry('arithmetic');D=mred(shrink(DD));cm=mred(red(D*invg(coeff(D,4,2),PP)))
 assert cm.degrees()[4]==2 and coeff(cm,4,2)==1
 invg(mred(red(coeff(cm,4,1)**2-4*coeff(cm,4,0))),PP)  # two distinct geometric fourths
 print('P9 monic true h4 calibration D',cm.degrees(),flush=True)
 def smd(f,h):
  assert coeff(h,4,h.degrees()[4])==1
  n=h.degrees()[4]
  while f and (v:=f.degrees()[4])>=n:
   f=mred(red(f-coeff(f,4,v)*s**(v-n)*h))
  return f
 for a,mu in [(TT,2),(CC,4)]:
  pow0=one;dps=[one]
  for j in range(mu):pow0=mred(red(pow0*cm));dps.append(pow0)
  for i in range(mu):
   f=mred(a);w=smd(f,dps[mu-i]);print('P9 Taylor ideal',mu,i,'coef terms',len(f),'remain',w.degrees() if w else 'ZERO',flush=True)
   assert not w
   a=a.derivative(2)
def sr(f,axis=4):
 n=f.degrees()[axis];return red(f*inv_constant(coeff(f,axis,n))) if f else f
def egcd(f,h):
 f,h=swap(f),swap(h)
 while h:
  _,r0=gd(f,h);f,h=h,mon(r0) if r0 else zero
 return swap(mon(f))
from math import comb
def algebra(d):
 if d is None:return red,inv_constant
 v=swap(d)
 def rem(f):
  if not f:return f
  # d monic in fourth variable, actual equation of the residual node.
  n=d.degrees()[4]
  while f and (k:=f.degrees()[4])>=n:f=red(f-coeff(f,4,k)*s**(k-n)*d)
  return f
 def inv(f):return swap(invg(swap(f),v))
 return rem,inv
def ljet(a,kk,dd,sd,alpha,rev,d,L):
 # local variables w and X with gamma=w or 1/w, fourth=alpha+X (or X=1/s).
 # Only homogeneous degrees <=L; future blow-up precisions decrease by the exact multiplicity.
 rem,iv=algebra(d)
 vals=[one]
 for j in range(sd):vals.append(rem(red(vals[-1]*alpha)))
 out={}
 for i in range(L+1):
  k=dd-i if kk=='inf' else i
  if k<0:break
  v=coeff(a,2,k);terms=[coeff(v,4,sd-j if rev else j) for j in range(sd+1)]
  for j in range(min(sd,L-i)+1):
   if not alpha:mv=terms[j]
   else:mv=rem(red(sum((terms[k]*vals[k-j]*comb(k,j) for k in range(j,sd+1)),zero)))
   if mv:out[i,j]=mv
 return out
def cone(f):
 m=min(sum(e) for e in f);return m,[f.get((m-j,j),zero) for j in range(m+1)]
def pgcd(a,b,rem,iv):
 def clean(aa):
  while aa and not aa[-1]:aa.pop()
  return aa
 a=clean(a.copy());b=clean(b.copy())
 while b:
  lc=iv(b[-1]);b=[rem(red(f*lc)) for f in b]
  while len(a)>=len(b):
   n=len(a)-len(b);v=a[-1]
   for j,z in enumerate(b):a[j+n]=rem(red(a[j+n]-v*z))
   clean(a)
  a,b=b,a
 ic=iv(a[-1]);return [rem(red(v*ic)) for v in a]
def blow(f,m,w,L,rem):
 pw=[one]
 for j in range(L+m):pw.append(rem(red(pw[-1]*w)))
 out={}
 for (i,j),v in f.items():
  for k in (range(j+1) if w else (j,)):
   e=(i+j-m,k)
   if sum(e)<=L:out[e]=out.get(e,zero)+comb(j,k)*v*pw[j-k]
 return {e:z for e,v in out.items() if (z:=rem(red(v)))}
def recur(a,b,d,mus,pre):
 orders=[];rem,iv=algebra(d);aa,bb=a,b;La=Lb=pre
 for j,(m,n) in enumerate(mus):
  m0,A=cone(aa);n0,B=cone(bb)
  assert (m0,n0)==(m,n) and La>=m and Lb>=n,(j,m,n,m0,n0)
  orders.append((m,n))
  if j+1==len(mus):break
  r=pgcd(A,B,rem,iv);k=len(r)-1;assert k>=1
  w=rem(red(-r[-2]/k));pw=[one]
  for v in range(k):pw.append(rem(red(pw[-1]*-w)))
  assert r==[rem(red(comb(k,i)*pw[k-i])) for i in range(k+1)]
  La-=m;Lb-=n
  aa=blow(aa,m,w,La,rem);bb=blow(bb,n,w,Lb,rem)
  print('    verified tangent degree',k,'next fourth slope (terms)',len(w),flush=True)
 return orders
def origin():
 a0,b0=coeff(TT,2,0),coeff(CC,2,0);G=egcd(a0,b0);D=egcd(G,G.derivative(4));xx=divK(G,red(D*D));assert xx.degrees()[4]==1 and D.degrees()[4]==2 and egcd(D,D.derivative(4))==1 and egcd(xx,D)==1
 vals=[]
 for name,d,al,rev,pre,ms in [('single',None,-coeff(xx,4,0),False,10,[(1,5),(1,2)]),('quadratic',D,s,False,8,[(2,2),(1,2)]),('infinite-fourth',None,zero,True,22,[(2,10),(2,4),(1,4),(1,2)])]:
  aa,bb=[ljet(a,'orig',n,k,al,rev,d,pre) for a,n,k in [(TT,45,11),(CC,140,50)]]
  print('origin',name,'local source jets',len(aa),len(bb),flush=True)
  o=recur(aa,bb,d,ms,pre);val=sum(m*n for m,n in ms)*(d.degrees()[4] if d is not None else 1);vals.append(val);print('origin',name,'multiplicity pairs',o,'contribution >=',val,flush=True)
 assert sum(vals)==53
def infinity():
 ta=coeff(TT,2,45);ca=coeff(CC,2,140);d=egcd(ta,ca)
 assert ta.degrees()[4]==11 and ca.degrees()[4]==50
 assert d.degrees()[4]==4 and egcd(d,ta.derivative(4))==1 # simple fourths in all four geometric residue points
 pre=4
 a,b=[ljet(f,'inf',n,sd,s,False,d,pre) for f,n,sd in [(TT,45,11),(CC,140,50)]]
 # Construct each of the four implicit fourth-coordinate sections in the
 # square-free product algebra K[s]/d and evaluate C through w^3.
 rem,iv=algebra(d);m,last=cone(a);assert m==1 and len(last)==2;dx=last[1];ix=iv(dx)
 def ev(f,y):
  pw=[[one]+[zero]*(pre-1)]
  for i in range(pre):pw.append([rem(red(sum((pw[-1][n-i]*y[i] for i in range(n+1)),zero))) for n in range(pre)])
  return [rem(red(sum((v*pw[j][n-i] for (i,j),v in f.items() if i<=n and j<pre),zero))) for n in range(pre)]
 y=[zero]*pre
 for j in range(1,pre):
  f=ev(a,y);assert all(not f[i] for i in range(j));y[j]=rem(red(-f[j]*ix))
 assert all(not w for w in ev(a,y));z=ev(b,y)
 print('infinite gamma: squarefree quartic has simple implicit terminal roots; true fifth along these four sections through degree 3',[(len(w)) for w in z],flush=True)
 assert all(not w for w in z)

if __name__=='__main__':
 TT,CC=primary();PP=mon(rank_source()[-2])
 infinity();origin();atp()
 print('source: infinity at least 16; origin at least 53; each P9 root at least 16. Ambient determinant grade 3790; split residue degree 3774 gives exact source degree.')
