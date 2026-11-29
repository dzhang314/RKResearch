"""Exact vertical fibers and the nowhere-null true arithmetic fifth quadratic."""
import sys
from pathlib import Path
sys.dont_write_bytecode=True
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'sdirk-eight-silent-eighth-single-hole-diagonal-finite'))
from diagonals import *
def res(f,h,i):
 n,m=f.degrees()[i],h.degrees()[i]
 a=[coeff(f,i,j) for j in reversed(range(n+1))];b=[coeff(h,i,j) for j in reversed(range(m+1))]
 V=[[zero]*j+a+[zero]*(m-1-j) for j in range(m)]+[[zero]*j+b+[zero]*(n-1-j) for j in range(n)]
 v={0:one}
 for row in V:
  w={}
  for mask,sub in v.items():
   for j,h in enumerate(row):
    if not h or mask&(1<<j):continue
    nm=mask|1<<j;sg=(-1)**(mask>>(j+1)).bit_count()
    w[nm]=w.get(nm,zero)+sg*red(sub*h)
  v=w
 return v[(1<<(n+m))-1]
def qres(A,B):
 assert A.degrees()[4]==2
 m=B.degrees()[4];c,b,a=[coeff(A,4,j) for j in range(3)]
 # Homogenized univariate Horner modulo a*y^2+b*y+c. At each
 # step, P = H*y+L scales by one a; final scale a^(m-1).
 H=coeff(B,4,m);L=coeff(B,4,m-1);power=one
 for j in reversed(range(0,m-1)):
  power=red(power*a)
  H,L=red(a*L-b*H),red(power*coeff(B,4,j)-c*H)
 return div(red(c*H**2-b*H*L+a*L**2),power)

def pg(f,p,tt,uu):
 ctx=nmod_mpoly_ctx.get(('g','y','R'),p);d={}
 for (t,u,i,s,y,r,x),a in f.to_dict().items():
  assert s==x==0 and int(a.q)%p
  e=i,y,r;d[e]=(d.get(e,0)+int(a.p)*pow(int(a.q),-1,p)*pow(tt,t,p)*pow(uu,u,p))%p
 return ctx.from_dict(d)
def uni(f,p):
 assert f.degrees()[1:]==(0,0)
 return nmod_poly([f.to_dict().get((i,0,0),0) for i in range(f.degrees()[0]+1)],p)
def bez(B,L):
 h,A,C=B.xgcd(L);assert h==1 and A*B+C*L==1
 seq=[[int(a) for a in f.coeffs()] for f in (B,L,A,C)]
 dig=sha256((';'.join(','.join(map(str,v)) for v in seq)).encode()).hexdigest()
 print('  gamma Bezout degrees/leading',[(f.degree(),int(f.leading_coefficient())) for f in (B,L)],'digest',dig,flush=True)
 return seq
def vertical(system,front):
 FA,FT,T,N,Q5=[at(f,zero,3) for f in system]
 B=res(FA,T,5)
 if front=='arithmetic':B=qres(Q5,B)
 d,ordg=B.degrees()[2],min(k[2] for k in B.to_dict())
 assert (d,ordg)==((90,21) if front=='star' else (228,42))
 C=div(B,g**ordg);assert coeff(C,2,0) and coeff(C,2,d-ordg)
 print(front,'exact s=0 terminal determinant degree',d,'exact diagonal order',ordg,'normalized',d-ordg)
 for p,tt,uu in ((193,167,88),(1201,168,566)):
  f,ft,tr,n,q,b,c=[pg(z,p,tt,uu) for z in (FA,FT,T,N,Q5,B,C)]
  assert [v.degrees()[2] for v in (f,ft,tr,n)]==[3,3,6,10]
  b0=f.resultant(tr,2);l=ft.resultant(n,2)
  if front=='arithmetic':
   assert (q.degrees()[1],b0.degrees()[1],l.degrees()[1])==(2,12,26)
   b0,l=q.resultant(b0,1),q.resultant(l,1)
  assert b0==b and b==c*b.context().gen(0)**ordg
  c,l=uni(c,p),uni(l,p);assert c.degree()==d-ordg and c[0]
  print(front,'vertical p,t,u',p,tt,uu)
  seq=bez(c,l)
  if arg.vectors and p==193:emit(seq,front)
def nonnull(Q5):
 # Three y-coefficients, any common (g,s) would force both source gamma parents.
 P=[coeff(Q5,4,j) for j in range(3)]
 assert [f.degrees()[2:4] for f in P]==[(4,2),(4,2),(4,1)]
 L,U=[res(P[0],p,3) for p in P[1:]]
 assert (L.degrees()[2],U.degrees()[2])==(16,12)
 print('arithmetic arithmetic-fifth nonnull, two source projections in s degrees 16 and 12 in g')
 for p,tt,uu in ((193,167,88),(1201,168,566)):
  l,u=[uni(pg(f,p,tt,uu),p) for f in (L,U)]
  assert (l.degree(),u.degree())==(16,12)
  seq=bez(l,u)
  if arg.vectors and p==193:emit(seq,'fifth')
def spanning():
 # Phi1 is a cubic kernel in Z and X. Its 4x4 power-coefficient
 # determinant is nonzero over Q; this is the only spanning assertion used.
 X=K.gen(6);Z=K.gen(5)
 l4,l3=poly(L4,X),poly(L3,X)
 phi=monic(red(at(l4,Z)*l3-at(l3,Z)*l4),X-Z,6)
 from itertools import permutations
 a=[[coeff(coeff(phi,5,i),6,j) for j in range(4)] for i in range(4)]
 d=zero
 for p in permutations(range(4)):
  sg=(-1)**sum(p[i]>p[j] for i in range(4) for j in range(i+1,4))
  prod=one
  for i in range(4):prod*=a[i][p[i]]
  d+=sg*prod
 assert d and all(not any(k) for k in d.to_dict())
 print('exact 4x4 cubic kernel determinant',str(d))
if __name__=='__main__':
 spanning()
 for front in ('star','arithmetic'):
  sys0=src(front);vertical(sys0,front)
  if front=='arithmetic':nonnull(sys0[-1])
