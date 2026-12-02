"""Original marked transport with the actual four-label hull and fifth/sixth double-clock split."""
import sys
from pathlib import Path
R=Path(__file__).resolve().parent.parent;sys.path.insert(0,str(R/'sdirk-nine-seven-edge-third-signed-zero-collided-second-excluded'));import pooled
from wide import curve,field,Bi,x as pi,y as cap,fetch,hashpolys
from itertools import product
def model(q,u,cn,iv):
 o,i=cn(0),cn(1);c=3*q;y,g,uni,cards=pooled.setup(q,u,cn,iv);M=g['m'];L=g['L'];U=curve.fac(uni);X=[o,i];ell=[7*q,-i];l3,l4=L(3),L(4);mul=curve.mul;ev=curve.ev
 def add(*f):return [sum((v[j]for v in f if j<len(v)),o)for j in range(max(map(len,f)))]
 def sc(a,f):return [a*v for v in f]
 def comp(f,x):
  h=[o]
  for v in reversed(f):h=add(mul(x,h),[v])
  return h
 def rem(f,h):
  f=list(f);n=len(h)-1
  for j in range(len(f)-1,n-1,-1):
   a=f[j]
   for k,v in enumerate(h):f[j-n+k]-=a*v
  return f[:n]
 def calc(t,E,kk):
  S=[t,-g['Y'],g['D']];B=g['B'](t);V4=mul(U,E);V3=mul([-c,i],E);ll=comp(L(2),ell);ll4=comp(l4,ell);pr=add(sc(2,ell),sc(-i,mul(add(ell,[-4*i]),ll)));A=add(mul(pr,B),sc(3,mul(ll,S)));G=add(sc(4,ell),sc(kk,add(ell,[-4*i])));W=add(mul(G,B),sc(-3*kk,S));Y=sc(2,mul(ell,add(sc(2,ll),[kk])))
  mu=lambda f:M(3,rem(f,V4));psi=lambda f:M(2,mul(S,f))-M(3,mul(B,f));de=lambda f:psi(rem(f,U));R4=lambda f:M(4,rem(f,U));w4=lambda f:M(3,mul(l4,rem(f,E)));F3=lambda f:M(3,mul(l3,rem(f,V3)));df3=lambda h:psi(l3)*ev(h,c)
  def mark(j):
   H=[o]*j+[i];z0=[mu(mul(mul(H,f),A))+de(mul(mul(H,f),pr))for f in([i],ell,mul(ell,ell))]
   z3=R4(mul(H,mul(Y,S)))-mu(mul(H,mul(ll4,W)))-de(mul(H,mul(ll4,G)))
   z4=w4(mul(H,W))-mu(mul(H,mul(l4,W)))-de(mul(H,mul(l4,G)))
   b=F3(mul(H,W))-mu(mul(H,mul(l3,W)))+df3(mul(H,G))-de(mul(H,mul(l3,G)))
   return z0[:2]+[b],z0+[z3,z4]
  v=[];w=[];ss0=M(3,mul(E,l3));ds=psi(l3);ws=ev(B,c)*ss0+ev(E,c)*ds
  for j,(h,hf)in enumerate(list(zip(uni,cards))+[(c,l3)]):
   aa=M(3,mul(E,hf));dd=psi(hf);en=ev(E,h);s=ev(S,h);Wa=ev(B,h)*aa+en*dd;l=7*q-h;a=(2*l-(l-4)*ev(L(2),l))*Wa+3*ev(L(2),l)*s*aa
   P0=4*l*Wa+kk*((l-4)*Wa-3*s*aa);g4=2*l*en*s*M(4,hf);w.append([a,l*a,l*l*a,(2*ev(L(2),l)+kk)*g4-ev(l4,l)*P0,-ev(l4,h)*P0])
   if j<4:
    vv=4*l*ws+kk*((l-4)*ws-3*s*ss0);v.append([a,l*a,-ev(l3,h)*P0+(vv if j==2 else o)])
  v.extend(mark(j)[0]for j in (1,2));w.extend(mark(j)[1]for j in (0,1));return v,w
 return calc
# Each form entry is bilinear in finite t and k by the formulas, and polynomial in (pi,C).
def tensor(q,u,pi,cap,cn,iv):
 o,i=cn(0),cn(1);mo=model(q,u,cn,iv);E=[pi,cap,i];a,b,c,d=[mo(t,E,k)for t,k in ((o,o),(i,o),(o,i),(i,i))]
 return [[[[((v,w-v),(z-v,r-w-z+v))for v,w,z,r in zip(aa,bb,cc,dd)]for aa,bb,cc,dd in zip(A,B,C,D)]for A,B,C,D in [x]][0]for x in zip(a,b,c,d)]
def exact():
 q,u=Bi(field.q),Bi(field.u);C,Q=tensor(q,u,pi,cap,Bi,Bi.inverse);assert len(C)==6 and len(Q)==7
 def degree(a):return max((sum(ij)for k in a for f in k for ij in f.d),default=-1)
 assert all(max(map(degree,r))<=h for M,ds in ((C,[1]*5+[2]),(Q,[1]*6+[2]))for r,h in zip(M,ds))
 assert all(z.is_zero()for M,n in ((C,2),(Q,3))for r in M for a in r[:n]for z in a[1])
 # c_{tau,0}+k c_{tau,1} is the entire top tau coefficient of each quartic input entry.
 def ev(f,a,b):return sum((z*a**i*b**j for (i,j),z in f.d.items()),field.nf(0))
 def rank(A):
  piv=0
  for k in range(5):
   j=next((i for i in range(piv,len(A))if not A[i][k].is_zero()),None)
   if j is None:continue
   A[piv],A[j]=A[j],A[piv];d=A[piv][k];row=[t/d for t in A[piv]]
   for i in range(piv+1,len(A)):n=A[i][k];A[i]=[v-n*w for v,w in zip(A[i],row)]
   piv+=1
  return piv
 ranks=[]
 for a in range(7):
  for b in range(7-a):
   W=[[[ev(v[0][1],a,b),ev(v[1][1],a,b)]for v in row]for row in Q]
   for k in (0,1,2):ranks.append(rank([[x+k*y for x,y in row]for row in W]))
 assert len(ranks)==84 and max(ranks)<=4
 print('complete original top-tau rank grid over the K-points pi+C<=6, k=0,1,2',len(ranks),[(i,ranks.count(i))for i in sorted(set(ranks))],'; all 21 five-row leading polynomials vanish exactly')
 print('all original scalar matrix coefficient terms/hash',*hashpolys(x for M in (C,Q)for r in M for e in r for v in e for x in v));return C,Q
if __name__=='__main__':exact()
