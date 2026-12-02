"""Stdlib literal donor split calibration and actual same-height two-row commutator."""
from fractions import Fraction as F
from math import comb
from pathlib import Path
import json
data=json.loads((Path(__file__).resolve().parent.parent/'sdirk-nine-seven-edge-ordinary-second-slack-regular-candidates/candidate-data.json').read_text())
def det(A,p):
 a=[r[:]for r in A];z=1
 for j in range(len(a)):
  k=next((i for i in range(j,len(a))if a[i][j]%p),None)
  if k is None:return 0
  if k!=j:a[j],a[k]=a[k],a[j];z=-z
  z=z*a[j][j]%p;d=pow(a[j][j]%p,-1,p)
  for i in range(j+1,len(a)):
   k=a[i][j]*d%p;a[i]=[(v-k*u)%p for v,u in zip(a[i],a[j])]
 return z
def control():
 p=1163;q=598;z=561;m=1065
 inv=lambda x:pow(x%p,-1,p)
 def r(s):w=F(s);return w.numerator*inv(w.denominator)%p
 ev=lambda A:sum(pow(z,j,p)*sum(r(a)*pow(q,i,p)for i,a in enumerate(row))for j,row in enumerate(A))%p
 assert not sum(c*pow(q,i,p)for i,c in enumerate(data['D']))%p and not ev(data['cubic'])and ev(data['shape_m']) and not (m*ev(data['shape_m'])+ev(data['shape_const']))%p
 u,v=[x for x in range(p)if (x*x-2*x+m)%p==0];t=2*q%p;c=3*q%p;T=(7*q+2)%p;B=1+m;yt=2*t*(t*t-2*t+m)*inv((5+m)*t-4*B)%p;dz=((1+2*t-t*t)*inv(2)+yt)%p
 def mu(j):
  f=[comb(j,i)*(-1)**(j-i)%p for i in range(j+1)]
  for _ in range(4):f=[(a-b)%p for a,b in zip([0]+[a*inv(i+1)for i,a in enumerate(f)],f+[0])]
  return sum(a*pow(T,i,p)*inv(i+1)for i,a in enumerate(f))%p
 hs=[0,u,v,t,z,c];ds=[inv(2),B*inv(2)%p,B*inv(2)%p,dz,dz]
 M=[[pow(h,j,p)for h in hs]+[0]for j in range(5)]+[[d*pow(h,j,p)%p for h,d in zip(hs,ds)]+[0,pow(c,j,p)]for j in range(2)]
 rhs=[mu(j)for j in range(5)]+[0,0];D=det(M,p)
 de=[det([[rhs[i]if j==k else M[i][j]for j in range(7)]for i in range(7)],p)for k in(5,6)];ds.append(de[1]*inv(de[0])%p);assert D
 E=[[pow(h,i,p)*pow(d,j,p)%p for h,d in zip(hs,ds)]for i,j in [(0,0),(1,0),(2,0),(3,0),(0,1),(1,1)]]
 val=det(E,p);assert val
 # Construct a strict eight-row graph independent of the calibration algebra; choose actual
 # on-second taps with weighted sum Y, distinct fourth clocks and nonzero taps (2 and 9).
 N=[[0]*8 for _ in range(8)];N[1][0]=u;N[2][0]=v;N[3][2]=1;N[3][1]=(yt-v)*inv(u)%p;N[3][0]=(t-sum(N[3]))%p
 N[4][1]=5;N[4][0]=z-5;N[5][3]=5;N[5][0]=c-5;N[6][5]=2;N[6][0]=4*q-2;N[7][5]=9;N[7][0]=4*q-8
 h=[sum(row)%p for row in N];assert h[:6]==hs
 def hop(v):return [sum(a*b for a,b in zip(row,v))%p for row in N]
 def clock(v):return [a*b%p for a,b in zip(h,v)]
 N2=hop(h);N3=hop(N2);N4=hop(N3);G=[(a-2*b+c0)%p for a,b,c0 in zip(hop(hop(clock(N2))),hop(clock(N3)),clock(N4))]
 assert G==[(x-4*q)*y%p for x,y in zip(h,N4)] and all(N4[j]for j in (6,7)) and not any(G[:7])and G[7]
 print('split K24 residue',p,q,z,m,'two physical donors',u,v,'third defect',ds[-1],'literal six-row determinant',val)
 print('strict path check height-four feeds',N4[-2:],'two-mark differences',G[-2:])
 return p,E,val,N4[-2:],G[-2:]
if __name__=='__main__':control()
