"""Independent stdlib: explicit cardinal Cramers, line p01=1 grid, and a 4-coordinate quotient-by-point test."""
from fractions import Fraction
from itertools import combinations
from math import comb,factorial
D=[9088,33280,-890624,87808,10756480,-23126432,18823840,-6588344,823543]
def run(p,q,B):
 inv=lambda x:pow(x%p,-1,p)
 def val(a,s):return sum(c*pow(s,j,p)for j,c in enumerate(a))%p
 assert not val(D,q)
 roots=lambda P:[x for x in range(p)if not val(P,x)]
 c=3*q%p;T=(7*q+2)%p
 def mu(n,j):
  return sum((-1)**(n-i+j-k)*comb(n,i)*comb(j,k)*factorial(k)*inv(factorial(k+i+1))*pow(T,k+i,p)for i in range(n+1)for k in range(j+1))%p
 def det(a):
  a=[r[:]for r in a];h=1
  for j in range(len(a)):
   k=next((i for i in range(j,len(a))if a[i][j]%p),None)
   if k is None:return 0
   if k!=j:a[j],a[k]=a[k],a[j];h=-h
   h*=a[j][j];vv=inv(a[j][j])
   for i in range(j+1,len(a)):
    w=a[i][j]*vv;a[i]=[(t-w*s)%p for t,s in zip(a[i],a[j])]
  return h%p
 def solve(a,b):
  d=det(a);assert d;return [det([[b[i]if k==j else x for k,x in enumerate(row)]for i,row in enumerate(a)])*inv(d)%p for j in range(len(a))]
 # Reconstruct the original complete B-eliminant at this q from literal c-coordinate evaluations, not from its Q(q) coefficients.
 mm=[mu(4,i)for i in range(3)];bc=(1+2*c-c*c)%p;rr=[]
 for b in range(1,p):
  h0=val([b-1,-2,1],c);Hmu=(mm[2]-2*mm[1]+(b-1)*mm[0])%p
  if not Hmu:continue
  e=b*(1-mm[0]*h0*inv(Hmu))%p
  # Original F4 expression on the third row. This code uses shifted polynomials L4,a,p instead of an eliminated coefficient array.
  L=(c**4-12*c**3+30*c*c+4*c-15)*inv(24)
  a=(15*b-2*(5*b+12)*c+(b+4)*c*c)*inv(12*b);p2=1+2*c-c*c
  if not (8*L+4*a*e+3*e*(e-p2))%p:rr.append(b)
 assert sorted(rr)==sorted([bc,B]);u,v=roots([B-1,-2,1]);x,y=roots([4+4*inv(B),-6,1]);hs=[0,u,v,x,y,c];ds=[1,B,B,1,1]
 # Solve true cardinal weights on six clocks plus w_c e_c from *literal* ordinary moment equations.
 H=[[pow(h,i,p)for h in hs]+[0]for i in range(5)]+[[d*pow(h,i,p)%p for h,d in zip(hs,ds)]+[0,pow(c,i,p)]for i in range(2)]
 w=solve(H,[mu(4,i)for i in range(5)]+[0,0]);ds.append(w[6]*inv(w[5])%p);before=list(zip(hs,ds));assert (ds[-1]-1)*(ds[-1]-B)%p
 print('complete literal diagonal section',p,q,'two β values including forbidden',rr,'six original weights',w[:6],'third e',ds[-1])
 phi=[(0,0),(1,0),(2,0),(0,1)];three=[(0,0),(1,0),(2,0),(3,0),(0,1),(1,1)];four=[(i,0)for i in range(5)]+[(i,1)for i in range(3)]+[(0,2)]
 def ev(modes,h,d):return [pow(h,i,p)*pow(d,j,p)%p for i,j in modes]
 def targets(pres,modes,n):
  M=[ev(modes,*point)for point in pres]
  cr=[solve(M,[int(j==i)for j in range(len(M))])for i in range(len(M))]
  def read(w,ft=modes):return [sum(s*mu(n,x+i)for s,(i,j)in zip(w,ft)if not y and not j)%p for x,y in phi]
  return [read(w)for w in cr],M,read
 rays,P,_=targets(before,three,3)
 # A transversal always has p01=1 after physical normalization. Directly recover the full
 # affine pencil by assigning a free coordinate. Exhaustiveness in characteristic zero is
 # independently shown by the homogeneous full-leading argument in the other source.
 J=list(combinations(range(4),2))
 def line(a,b):
  # Cofactors are evaluated as literal determinants of 4 clipped coordinate columns.
  e=[[int(i==j)for i in range(4)]for j in range(4)]
  return [det([a,b,e[i],e[j]])for i,j in J]
 lines=[line(ev(phi,*a),b)for a,b in zip(before,rays)]
 sub=next((ss,om,tt)for ss in combinations(range(6),4)for om in range(1,6)if det(tt:=[[lines[i][j]for j in range(1,6)if j!=om]for i in ss]));ss,om,K=sub
 v0=solve(K,[-lines[i][0]for i in ss]);v1=solve(K,[-lines[i][om]for i in ss]);dirs=[]
 for h in range(p):
  u0=[(a+h*b)%p for a,b in zip(v0,v1)];v0i=iter(u0);w=[1]+[h if j==om else next(v0i)for j in range(1,6)]
  if not(w[5]-w[1]*w[4]+w[2]*w[3])%p and all(not sum(a*b for a,b in zip(r,w))%p for r in lines):dirs.append(w)
 assert len(dirs)==2;fib=[]
 for w in dirs:
  roots4=roots([w[3],-w[1],1]);assert len(roots4)==2
  mid=[(x,(w[2]*x-w[4])%p)for x in roots4];points=before+mid
  assert all(det([ev(phi,*a),ray,ev(phi,*mid[0]),ev(phi,*mid[1])])==0 for a,ray in zip(before,rays))
  modes=next([four[j]for j in ck]for ck in combinations(range(9),8)if det([ev([four[j]for j in ck],*a)for a in points]));om=next(m for m in four if m not in modes)
  rays5,P,read=targets(points,modes,2);cc=solve(P,[ev([om],*a)[0]for a in points]);cp=[(a-b)%p for a,b in zip(read([1],[om]),read(cc))];assert any(cp)
  eq=[line(ev(phi,*a),b)for a,b in zip(points,rays5)]
  e=[[int(i==j)for i in range(4)]for j in range(4)];KK=[[det([ev(phi,*a),b,cp,f])for f in e]for a,b in zip(points,rays5)]
  assert all(not sum(k*v for k,v in zip(r,cp))%p for r in KK)
  witness=next((rs,cs,det(S))for rs in combinations(range(8),3)for cs in combinations(range(4),3)if det(S:=[[KK[i][j]for j in cs]for i in rs]))
  print('place',p,'actual four clocks/defects',mid,'quartic zero-on-prefix image',cp,'independent quotient minor',witness)
  fib.append((p,mid,cp,witness))
 return fib
if __name__=='__main__':run(103,11,5);run(331,17,30)
