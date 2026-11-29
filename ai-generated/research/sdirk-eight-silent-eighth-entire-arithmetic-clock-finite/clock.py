"""Two exact saturated clock parents for the entire genuine quadratic-reverse arithmetic chart."""
import sys
from pathlib import Path
sys.dont_write_bytecode=True
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'sdirk-eight-silent-eighth-star-four-gauss-contacts'))
from contacts import *
from fifth_graph import lift,zY,Y,yy
@lru_cache(None)
def fifth():
 (E,Et,PA,PT,Q5,J,rs),(A,B,m,ha,hb,H,D,RA,RT,ellY,_,_)=geometry('arithmetic')
 from fifth_graph import gg,ss,invc
 a,b,q,q5=[rd(gg*v) for v in (A,B,ss,yy)]
 delta=rd(gg**2*(B-A)*(ss-A)*(ss-B)*H)
 e3=rd((yy-A)*(yy-B)*(yy-ss))
 M=rd(J*Az(H,4,yy)-e3*rs)
 def el(f,x):return rd(sum((x**i*v for i,v in enumerate(f)),zY))
 row=[]
 for n in range(3):
  def SX(x):return rd(x*el(L4,x) if n==0 else -el(L4,x) if n==1 else el(L3,x))
  ff=rd((ss-B)*H*invc(ha)*SX(a)*(q5-b)*(q5-q)-(ss-A)*H*invc(hb)*SX(b)*(q5-a)*(q5-q)+(B-A)*SX(q)*(q5-a)*(q5-b))
  row.append(rd(M*ff-J*delta*SX(q5)))
 return row,Q5
def sign_t(v):return coeff(v,0,0)-t*coeff(v,0,1)
def divK(f,v):
 """Use the cubic adjugate and quadratic conjugate to turn an intended
 K[g,s,z] exact division into native rational-polynomial division."""
 if v.degrees()[1]>0:
  mat=[[coeff(red(v*u**j),1,i) for j in range(3)] for i in (1,2)];b,c=mat
  co=red(sum((u**j*red(b[(j+1)%3]*c[(j+2)%3]-b[(j+2)%3]*c[(j+1)%3]) for j in range(3)),zero))
  norm=red(v*co);assert norm.degrees()[1]==0
 else:co=one;norm=v
 if norm.degrees()[0]>0:
  v0=sign_t(norm);co=red(co*v0);norm=red(norm*v0)
 assert not any(i or j for i,j,*_ in norm.to_dict())
 q,rr=divmod(red(f*co),norm);assert not rr and red(q*v)==f
 return q
@lru_cache(None)
def src():
 M=fourth_row('arithmetic')
 _,(AA,BB,_,_,_,H0,*_)=geometry('arithmetic');A,B,H=shrink(AA),shrink(BB),shrink(H0);x=1-g;c=red(x-g*u)
 guards=[g,s-A,s-B,x-g*A,x-g*B,c-g*A,c-g*B,x-g*s,c-g*s,H]
 def gauge(f,vs):
  for i,n in enumerate(vs):
   if n:
    d=red(guards[i]**n);f=divK(f,d)
  return f
 h,j=[gauge(mat_minor(*(M[k] for k in tag)),ex) for tag,ex in [((0,1,2),(4,2,2,1,1,1,1,1,1)),((0,1,3),(4,1,1,1,1,0,0,1))]]
 assert h.degrees()[2:]==(20,3,17) and j.degrees()[2:]==(22,4,20)
 raw=syl(h,j,3);assert raw.degrees()[2:]==(122,0,68)
 exp=(15,12,12,1,1,1,1,1,1,6);R=gauge(raw,exp);assert R.degrees()[2:]==(101,0,24)
 print('exact terminal minors grades (g,z,s):',h.degrees()[2:],j.degrees()[2:],'genuine 7x7 Sylvester',raw.degrees()[2:],'true factors',exp,'retained',R.degrees()[2:],flush=True)
 W4,Q5=fifth();YY=[[lift(v) for v in row] for row in M]+[W4]
 def d(a,b,c):return rd(sum((rd(a[i]*b[(i+1)%3]-b[i]*a[(i+1)%3])*c[(i+2)%3] for i in range(3)),zY))
 L=sum((d(*(YY[i] for i in tag)) for tag in combinations(range(5),3)),zY)
 assert L.degrees()[2:]==(41,4,34,6) and Q5.degrees()[2:]==(4,0,2,2)
 print('unit-weight sum of all 10 rank-safe minors (g,z,s,y)',L.degrees()[2:],'fifth graph',Q5.degrees()[2:],flush=True)
 return R,h,L,Q5,j
def trop(rows,axis):
 # Exact support over-estimate of one determinant, grouped by exponent of the
 # elimination output's y variable and maximising the other coordinate.
 D={0:{0:0}}
 for row in rows:
  E={}
  for mask,V in D.items():
   for j,h0 in enumerate(row):
    if h0 and not(mask&(1<<j)):
     dest=E.setdefault(mask|(1<<j),{})
     for i0,q in V.items():
      for i1,w in h0.items():
       i=i0+i1;dest[i]=max(dest.get(i,-1),q+w)
  D=E
 return D[(1<<len(rows))-1]
def matrow(a,b):
 n,m=len(a)-1,len(b)-1
 return [[{}]*i+a+[{}]*(m-i-1) for i in range(m)]+[[{}]*i+b+[{}]*(n-i-1) for i in range(n)]
def bound(h,L,Q5,idx):
 def terms(f,k):
  U={}
  for v in f.to_dict():
   if v[3]==k:U[v[5]]=max(U.get(v[5],-1),v[idx])
  return U
 B=trop(matrow([terms(lift(h),k) for k in range(3,-1,-1)],[terms(L,k) for k in range(4,-1,-1)]),idx)
 A=terms(Q5,0)
 src=matrow([{0:A[i]} if i in A else {} for i in range(2,-1,-1)],[{0:B[i]} if i in B else {} for i in range(18,-1,-1)])
 # Only scalar weights now; use the assignment problem via the subgroup with
 # identical shifted rows, solved by the resultant's homogeneity in Q5's roots.
 # Alternative: resultant(Q2,B18) = A2^18 * B(r1)*B(r2); Newton tropical roots.
 # Direct Hungarian on this 20x20 exact integer matrix is cheap, no SciPy dependency.
 hsize=len(src);big=100000
 def assignment(matrix):
  n=len(matrix);uu=[0]*(n+1);vv=[0]*(n+1);pp=[0]*(n+1);way=[0]*(n+1)
  for i in range(1,n+1):
   pp[0]=i;j0=0;mini=[big*10]*(n+1);used=[False]*(n+1)
   while True:
    used[j0]=True;i0=pp[j0];delta=big*10;j1=0
    for j in range(1,n+1):
     if not used[j]:
      cur=matrix[i0-1][j-1]-uu[i0]-vv[j]
      if cur<mini[j]:mini[j]=cur;way[j]=j0
      if mini[j]<delta:delta=mini[j];j1=j
    for j in range(n+1):
     if used[j]:uu[pp[j]]+=delta;vv[j]-=delta
     else:mini[j]-=delta
    j0=j1
    if not pp[j0]:break
   while j0:jj=way[j0];pp[j0]=pp[jj];j0=jj
  cost=sum(matrix[pp[j]-1][j-1] for j in range(1,n+1));assert all(uu[i+1]+vv[j+1]<=matrix[i][j] for i in range(n) for j in range(n)) and cost==sum(uu[1:])+sum(vv[1:]);return cost
 val=-assignment([[-z[0] if z else big for z in row] for row in src]);return B,val
def spec(f,p,t0,u0,co,axis):
 C=nmod_mpoly_ctx.get(('clock','y','z'),p);d={}
 for es,v in f.to_dict().items():
  t,u,g,z,s,y=(*es,0) if len(es)==5 else es;e=(s if axis==2 else g,y,z)
  q=(int(v.p)*pow(int(v.q),-1,p)*pow(t0,t,p)*pow(u0,u,p)*pow(co,g if axis==2 else s,p))%p;d[e]=(d.get(e,0)+q)%p
 return C.from_dict(d)
def uP(f,p):return nmod_poly([int(f.to_dict().get((j,0,0),0)) for j in range(f.degrees()[0]+1)],p)
def cert(a,b,p):
 q=b%a;d,U,V=a.xgcd(q);assert d==1 and U*a+V*q==1
 seq=[[int(q) for q in f.coeffs()] for f in (a,q,U,V)]
 return seq,sha256((';'.join(','.join(map(str,z)) for z in seq)).encode()).hexdigest()
def probe():
 R,h,L,Q,j=src();gmax=bound(h,L,Q,2)[1];smax=bound(h,L,Q,4)[1]
 print('matching upper bidegrees (gamma,s)',gmax,smax,'clock-pair intersection upper',101*smax+24*gmax,flush=True)
 for p,t0,u0 in ((1129,203,238),(1783,79,191)):
  for axis,co in ((2,2),(4,4)):
   A,H,M,F=[spec(v,p,t0,u0,co,axis) for v in (R,h,L,Q)]
   assert H.degrees()[2]==3 and M.degrees()[2]==4 and F.degrees()[1]==2
   B=H.resultant(M,2);assert B.degrees()[1]==18
   C=F.resultant(B,1);a,c=uP(A,p),uP(C,p)
   assert a.degree()==(24 if axis==2 else 101)
   assert c.degree()<=(smax if axis==2 else gmax)
   seq,dig=cert(a,c,p)
   print('place',p,t0,u0,'fixed',('gamma' if axis==2 else 's'),co,'inner z,y degree preservation',3,4,2,18,'clock degrees/LC',a.degree(),int(a.leading_coefficient()),c.degree(),int(c.leading_coefficient()),'Bezout digest',dig,flush=True)
   if args.vectors and p==1129:emit(seq)

def flat():
 R,h,L,Q5,j=src()
 _,(AA,BB,_,_,_,hs,ds,*_)=geometry('arithmetic');A,B,H,D=[shrink(v) for v in (AA,BB,hs,ds)]
 L0=divK(coeff(j,3,4),g);U=coeff(h,3,0)
 for v in (g**7,red((s-A)**3),red((s-B)**3),red(H*H),D):U=divK(U,v)
 V=coeff(h,3,3);P=syl(U,V,4)
 assert [v.degrees()[2:] for v in (L0,U,V,P)]==[(13,0,0),(9,0,3),(14,0,2),(60,0,0)]
 for p,t0,u0 in ((1129,203,238),(1783,79,191)):
  a,b=(uP(spec(v,p,t0,u0,0,4),p) for v in (L0,P))
  assert (a.degree(),b.degree())==(13,60)
  seq,dig=cert(a,b,p)
  print('no flat terminal ratio: physical (3,2) s-Sylvester and independent scalar',p,a.degree(),int(a.leading_coefficient()),b.degree(),int(b.leading_coefficient()),'Bezout',dig,flush=True)
  if args.vectors and p==1129:emit(seq)
if __name__=='__main__':probe();flat()
