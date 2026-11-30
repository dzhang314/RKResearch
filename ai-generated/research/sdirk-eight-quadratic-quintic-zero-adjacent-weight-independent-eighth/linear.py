"""A fixed 36-row physical linear system and one original order-eight mixed moment."""
from source import *
def actual_data(U,W,G,X,h):
 ORD=(1,2,3,4,5,6,8,9);q=W.one()
 for i in ORD:q*=W.gen()-X[i]
 b=[U(0)]*10;ww=[U(0)]*10
 for i in ORD:
  a=q//(W.gen()-X[i]);b[i]=sum((v*G**(-j)/(j+1) for j,v in enumerate(a.coeffs())),U(0))/a(X[i])
 assert all(sum((v*x**j for v,x in zip(b,X)),U(0))==G**(-j)/(j+1) for j in range(8))
 for i in ORD:ww[i]=-(X[9]-X[7])*h[i]*b[i]/((X[i]-X[7])*h[9])
 ww[7]=-sum(ww,U(0));return b,ww
def matrix(U,G,X,h,b,w,vu):
 ks=[(i,j) for i in range(1,10) for j in range(1,i)];n=len(ks);assert n==36;rows=[]
 def add(terms,rhs):
  eq=[U(0)]*n+[rhs]
  for i,j,v in terms:
   if i<j:continue
   if i==j:eq[-1]-=v
   elif j==0:eq[-1]-=2*h[i]*v
   else:eq[ks.index((i,j))]+=v
  rows.append(eq)
 # Physical row 3 uses moment 0, row 4 moments 0,1, rows 5--10 all three.
 for i in range(2,10):
  for k in range(min(i-1,3)):
   goal=(X[i],X[i]**2/2,X[i]**3/3+2*h[i]/3)[k];add([(i,j,X[j]**k) for j in range(i+1)],goal)
 # Physical columns 2--6, 2--5, 2--4, respectively.
 for j in range(1,6):add([(i,j,v) for i,v in enumerate(b)],b[j]*(1/G-X[j]))
 for j in range(1,5):add([(i,j,b[i]*(2*X[i]-1/G)) for i in range(10)],w[j]+b[j]*(1/G-X[j])*X[j])
 for j in range(1,4):add([(i,j,v) for i,v in enumerate(w)],w[j]*(1-(X[j]-X[9])/(1+2*vu-vu**2)))
 ij=[(i,j) for i in range(10) for j in range(i+1)]
 for k,l in ((2,3),(2,4),(3,3)):add([(i,j,b[i]*X[i]**k*X[j]**l) for i,j in ij],G**(-k-l-1)/((l+1)*(k+l+2)))
 add([(i,j,b[i]*h[i]*X[j]**3) for i,j in ij],U(0));assert len(rows)==37;return rows
def det(U,a):
 a=[row[:] for row in a];n=len(a);res=U(1)
 for i in range(n):
  w=next((j for j in range(i,n) if not a[j][i].is_zero()),None)
  if w is None:return U(0)
  if w!=i:a[i],a[w]=a[w],a[i];res=-res
  res*=a[i][i]
  for j in range(i+1,n):
   f=a[j][i]/a[i][i]
   if not f.is_zero():
    for k in range(i+1,n):a[j][k]-=f*a[i][k]
 return res
def test(K,Z,fr,p,vt,vu,weight,vs,Q,L,Y,rho,mm,unit):
 value=1;total=0
 for f,e in factors(mm):
  assert e==1;U,W,ip,z=extend(K,Z,f);z1=-ip(mm[1]/mm[2])-z;N=weight*f.degree();G,A,B,m,ha,hb,s,hs,x,c,d=map(ip,vs);y=ip(Y);Q0=cast(W,Q,ip);L0=cast(W,L,ip);dt=G*(B-A);a=ip(unit)
  X=[U(1),A,B,s,y,z,z1,d/G,c/G,x/G]
  for i,j in itertools.combinations(range(1,10),2):a*=X[i]-X[j]
  for xi in X[1:]:a*=Q0(G*xi)
  assert not a.is_zero();h=[U(0)]+[dt*L0(G*xi)/Q0(G*xi) for xi in X[1:]];assert h[1]==ha and h[2]==hb and h[3]==hs
  a*=h[9];assert not a.is_zero();b,w=actual_data(U,W,G,X,h);assert w[9]==-b[9] and w[8]==-(1+2*vu-vu**2)*b[8]
  for i in (1,2,3,4,5,6,8,9):a*=b[i]
  mat=matrix(U,G,X,h,b,w,vu);d1=det(U,[row[:-1] for row in mat[:-1]]);d2=det(U,mat);a*=d1*d2;assert not a.is_zero()
  value=value*int(a.norm())%p;total+=N
 return value,total
