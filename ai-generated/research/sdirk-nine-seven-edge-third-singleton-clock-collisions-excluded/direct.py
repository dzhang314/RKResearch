"""Independent stdlib: explicit cardinal Cramers, line p01=1 grid, and a 4-coordinate quotient-by-point test."""
from fractions import Fraction
from itertools import combinations
from math import comb,factorial
D=[9088,33280,-890624,87808,10756480,-23126432,18823840,-6588344,823543]
def run(tag,p,q):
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
 m=[mu(4,j)for j in range(5)]
 # Enumerate missing w using the scalar source-cardinal and the degree-four marked cardinal before either simplification.
 possible=[]
 for w in range(p):
  s=(6-w)%p
  try:
   if tag=='first':
    B=(1+2*c-c*c)%p;D0=-B*(w**3-6*w*w+3*w+4)*inv((4+B)*w-4*B)%p
    pp=(w*w-6*w+3+(4+B)*D0*inv(B))%p
   else:
    pp=c*(s-c)%p;D0=(1+w*pp*inv(4))%p;B=16*D0*inv((s-2)*pp+24*s-4*s*s-16)%p
   if not all(t%p for t in [B,B-1,D0,D0-1,B-D0,pp]):continue
   HH=[(B-1)*pp,-2*pp-(B-1)*s,pp+2*s+B-1,-s-2,1]
   W=sum(x*y for x,y in zip(HH,m))*inv((B-1)*pp)%p
   res=((1-D0)*(B-1)*W+D0*(m[2]-2*m[1]+(B-1)*m[0])if tag=='first'else (1-B)*pp*W+B*(m[2]-s*m[1]+pp*m[0]))
   if res%p:continue
  except ValueError:continue
  possible.append((w,B,D0,s,pp))
 assert len(possible)==(2 if tag=='first'else 1)
 print('raw undivided two-cardinal residue directions',tag,p,q,[v[0] for v in possible])
 for w,B,D0,s,pp in possible:
  u,v=roots([B-1,-2,1]);x,y=roots([pp,-s,1]);early=[0,u,v,x,y];assert len(set(early))==5
  ef=[1,B,B,D0,D0];G=ef[early.index(c)]
  hs=early+[c];weights=solve([[pow(t,j,p)for t in early]for j in range(5)],m)
  # Signed pooled R4 moments on five genuine labels. Do not split or equate the colliding individual site weights.
  delta=(-sum(a*b for a,b in zip(weights,ef)))%p
  E=(-sum(a*b*b for a,b in zip(weights,ef))*inv(delta)-G)%p
  assert delta*(E-G)%p;ds=ef+[E];before=list(zip(hs,ds));print('actual moved coordinate and five merged weights',w,E,weights)
  # Independent unmerged six-coordinate solve after reconstructing the feature E, with the two contributions at c separate.
  su=[[pow(t,j,p)for t in hs]for j in range(5)]+[ds];wu=solve(su,m+[0]);assert wu[-1]*(E-G)%p==delta
  assert all(sum(w0*e0*h0**j for w0,e0,h0 in zip(wu,ds,hs))%p==0 for j in range(3))
  assert sum(w0*e0*e0 for w0,e0 in zip(wu,ds))%p==0
  pooled=[sum(a for a,vv in zip(wu,hs)if vv==t)%p for t in early];assert pooled==weights
  kc=(4+B)*c-4*B;F3c=((c**3-6*c*c+3*c+4)*inv(6)+kc*E*inv(6*B))%p;assert wu[-1]*F3c%p==mu(7,0)!=0
  print('unmerged true six R4 entries, third coordinate λ factor',wu,F3c)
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
if __name__=='__main__':
 for tag,p,q in [('first',409,2),('first',2539,2188),('second',107,42),('second',127,95)]:run(tag,p,q)
