"""Finite diagnostic, no characteristic-zero existence or sufficiency is claimed."""
from flint import nmod_mat
from math import comb
def checkK5():
 p=1163;q=598;m=1065;z=561;hs=[0,203,962,33,561,631];ds=[582,533,533,5,5,132];beta=(1+m)%p
 mat=lambda a:nmod_mat(a,p);iv=lambda a:pow(int(a)%p,-1,p)
 def pp(x):return(1+2*x-x*x)*iv(2)%p
 modes=[(0,0),(1,0),(2,0),(3,0),(0,1),(1,1)]
 def feature(h,d,mm):return [pow(h,i,p)*pow(d,j,p)%p for i,j in mm]
 def inputf(h,d):return feature(h,d,modes)
 def puref(h,d):return feature(h,d,[(0,1),(1,1),(2,1),(0,2)])
 def model(h,j):return ((pow(h,j+1,p)-(-1)**(j+1))*iv(j+1)-pow(h,j,p))%p if j<4 else 0
 N=[[0]*8 for _ in range(8)];N[1][0]=hs[1];N[2][0]=hs[2]
 for j in [3,4]:
  s=hs[j];Y=(ds[j]-pp(s))%p;Z=s*Y*iv(2)%p;u,v=hs[1:3];abc=mat([[u,v],[u*u,v*v]]).solve(mat([[Y],[Z]])).entries()
  N[j][1],N[j][2]=map(int,abc);N[j][0]=(s-N[j][1]-N[j][2])%p
 E=mat([inputf(h,d)for h,d in zip(hs,ds)]);E4=mat([puref(h,d)for h,d in zip(hs[:4],ds[:4])])
 rad=mat([[(sum(t*int(E[i,j])for i,t in enumerate(N[k][:k]))-model(hs[k],j))%p for j in range(6)]for k in range(4)])
 solv=E4.solve(rad)
 def tap(h,d):
  K=mat([puref(h,d)])*solv+mat([[model(h,j)for j in range(6)]])
  return [int(x) for x in (K*E.inv()).entries()]
 # actual third row has only lower taps, full six-fitted E3 coordinates
 N[5][:6]=tap(hs[5],ds[5]);assert N[5][4]==N[5][5]==0
 def col(A,i):return [int(row[i])for row in A.tolist()]
 def mm(a):return mat([[x]for x in a])
 def hprod(xx,yy):return [u*v%p for u,v in zip(xx,yy)]
 F=[1]+[0]*5
 def polH(f):return [(v-u)%p for u,v in zip(f+[0],[0]+f)]
 def polN(f):return [(u-v)%p for u,v in zip([0]+[iv(i+1)*v for i,v in enumerate(f)],f+[0])]
 # Use literal NR/H polynomials in s (h=s-1).
 for xy in [[(766,951),(786,264)]]:
  for i,(h,d) in enumerate(xy):N[6+i][:6]=tap(h,d)
  H=hs+[h for h,d in xy];darr=ds+[d for h,d in xy]
  def hop(v):return [sum(a*b for a,b in zip(row,v))%p for row in N]
  poly=[1];cols=[('id',[1]*8,poly)];words=cols
  for grade in range(1,6):
   nex=[]
   for (tg,w,f)in words:nex.extend([('N'+tg,hop(w),polN(f)),('H'+tg,hprod(H,w),polH(f))])
   cols+=nex;words=nex
  P=mat([r+[0]*(6-len(r))for tg,w,r in cols]);V=mat([w for tg,w,r in cols]);unused=0
  PV=mat([r+[0]*(6-len(r))+w for _,w,r in cols]);rk=PV.rank()-P.rank()
  assert rk==7 and V.rank()==8 and all(N[i][5]for i in(6,7))
  print('residue middle rows',xy,'tap3s',N[6][5],N[7][5],'linear WORD K5 prefix rank',rk,'total E5prefix rank',V.rank())
  T=(7*q+2)%p
  def mu(n,j):
   f=[comb(j,k)*(-1)**(j-k)%p for k in range(j+1)]
   for _ in range(n):f=[(u-v)%p for u,v in zip([0]+[k*iv(i+1)for i,k in enumerate(f)],f+[0])]
   return sum(v*pow(T,j,p)*iv(j+1)for j,v in enumerate(f))%p
  P5=[(i,0)for i in range(6)]+[(i,1)for i in range(4)]+[(i,2)for i in range(2)]
  Mv=mat([[pow(h,i,p)*pow(d,j,p)%p for h,d in zip(H,darr)]for i,j in P5]);Av=mat([rr+[mu(3,i)if j==0 else 0]for rr,(i,j) in zip(Mv.tolist(),P5)])
  assert Mv.rank()==Av.rank()==8
  print('all twelve required readings',Mv.rank(),Av.rank())
  # Also add true rooted products h^i d^j, d*(Nd), plus clock closure.
  dcol=mm(darr);nd=hop(darr)
  extras=[('dNd',hprod(darr,nd),[0]),('hd2',hprod(H,hprod(darr,darr)),[0]),('Nd2',hop(hprod(darr,darr)),[0])]
  xx=cols+extras;PVe=mat([r+[0]*(6-len(r))+w for _,w,r in xx])
  assert PVe.rank()-P.rank()==7
  print('genuine square-added sampled prefix rank',PVe.rank()-P.rank())
if __name__=='__main__':checkK5()
