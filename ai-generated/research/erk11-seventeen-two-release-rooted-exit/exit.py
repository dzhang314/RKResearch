"""Five true rooted equations rigorously exclude size-nine second Beta across
the three physical directions on both analytically isolated two-release prefixes."""
from pathlib import Path
import json,sys,itertools
from math import factorial as fac
root=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(root/'erk11-seventeen-two-release-crossing'));sys.path.insert(0,str(root/'erk11-seventeen-released-twelfth'))
import gate as g,replant as k
I=g.I; cs=g.cst;z=cs(0);o=cs(1)
def plus(li):return sum(li,z)
def prod(li):
 a=o
 for b in li:a=a*b
 return a
def dot(u,v):return plus(a*b for a,b in zip(u,v))
def sign(x):return 1 if x.lo>0 else -1 if x.hi<0 else 0
def maglo(x):return min(abs(x.lo),abs(x.hi))if sign(x)else 0
def solve(mat,rhs):
 n=len(rhs);rr=[r.copy()+[c]for r,c in zip(mat,rhs)]
 for j in range(n):
  i=max(range(j,n),key=lambda i:maglo(rr[i][j]));rr[j],rr[i]=rr[i],rr[j];q=rr[j][j];assert sign(q),(j,q.lo/g.U,q.hi/g.U)
  rr[j]=[x/q for x in rr[j]]
  for i in range(j+1,n):
   a=rr[i][j];rr[i]=[x-a*b for x,b in zip(rr[i],rr[j])]
 t=[z]*n
 for j in reversed(range(n)):t[j]=rr[j][-1]-dot(rr[j][j+1:n],t[j+1:])
 return t
def det(mat):
 if len(mat)==1:return mat[0][0]
 return plus((o if i%2==0 else -o)*v*det([row[:i]+row[i+1:]for row in mat[1:]])for i,v in enumerate(mat[0]))
def box():
 m,_,_=g.run();rr=g.sq(cs(3));ss=g.sq(cs(7));tt=g.sq(cs(147)+cs(42)*ss);radicals=[o,rr,ss,rr*ss,tt,rr*tt,ss*tt,rr*ss*tt];fx=lambda q:plus(cs(w,q[1])*v for w,v in zip(q[0],radicals));rad=g.U>>220;X=[I(v.lo-rad,v.hi+rad)for v in m]
 data=json.loads((root/'erk11-seventeen-two-release-crossing/newton-data.json').read_text());M=[[I(w)for w in v]for v in data['inverse']]
 base=g.vals(m,fx,cs)[0];J,_=g.vals([g.J(x,[cs(int(i==j))for j in range(3)])for i,x in enumerate(X)],fx,cs)
 dz=max(dot(r,base).mag()for r in M);dq=max(sum((cs(int(i==j))-dot(r,[v.d[j]for v in J])).mag()for j in range(3))for i,r in enumerate(M))
 assert dz<rad//4 and dq<g.U//4
 a,s,p=X;t=(s-g.sq(s*s-cs(4)*p))/cs(2);u=(s+g.sq(s*s-cs(4)*p))/cs(2);D=g.vals(X,fx,cs)[1];r=[i[1]/i[2]for i in D];cap=r[0]*fx(g.DD[0])/(r[2]*fx(g.DD[3]))
 return fx,a,t,u,cap
def cardinal(sites,j,k):
 q=[o];den=o
 for l,v in enumerate(sites):
  if j==l:continue
  q=[-v*q[0]]+[q[i-1]-v*q[i]for i in range(1,len(q))]+[q[-1]];den=den*(sites[j]-v)
 return plus(v*cs(fac(n),fac(n+k+1))for n,v in enumerate(q))/den
def catalogue(A,top):
 V=[];E=[]
 for n,t in zip(k.ns,k.T):
  if n>top:break
  v=[prod(E[c][i]for c in t)for i in range(len(A))];V.append(v);E.append([cs(n)*dot(rr,v)for rr in A])
 return V
def ixrows(fx,old11,a,cap,t):
 # Every size-six numerical column at the unchanged first 10 plus the eleventh
 # and twelfth is in the joint old10+six polynomial target span. rank=12 exact.
 a10=[v[:10]for v in k.Fh];aug=[r+[k.rat(int(n==j))for j in range(1,7)]for n,r in zip(k.ns[:37],a10)];assert len(k.echelon(aug)[0])==12
 augold=[r+[k.Fh[i][10]]for i,r in enumerate(aug)];assert len(k.echelon(augold)[0])==12
 # First nine give a size-five decoder regardless of later entries.
 return k.decoder([v[:9] for v in k.Fh],5)
def run(br):
 fx,a,t,u,cap=box()
 if br:t,u=u,t
 co=[fx(c)for c in g.cr[:11]];c=[a*v for v in co]+[t,u,o];old=[[a*fx(q)for q in row]for row in k.A[:11]];p5=ixrows(fx,old,a,cap,t);p5=[[fx(y)for y in rr]for rr in p5]
 def pp(P,x):
  s=z
  for v in reversed(P):s=s*x+v
  return s
 def read(x,integ):
  cols=list(zip(*p5));return [pp([z]+[y/cs(j+1)for j,y in enumerate(col)]if integ else col,x)for col in cols]
 honest=[a*v for v in read(co[10],True)]+[z];old[-1]=[cap*p+(o-cap)*q for p,q in zip(old[-1],honest)]
 a12=[a*p for p in read(t/a,True)]+[z]*2;A12=old+[a12];vv=catalogue(A12,6)
 ids0=[[0,3,36,1,25,29,7,16,4,33,2,10],[0,3,36,25,1,29,16,7,2,33,5,9]][br]
 r5=solve([vv[i]for i in ids0],[cs(fac(k.ns[i]-1),fac(k.ns[i]+5))for i in ids0])
 # True rank 12 is certified by nonzero pivots in the preceding solve; since
 # joint augmented rank is at most 12 above, all 37 equations follow, not from
 # interval containment.
 ids=[0,6,7,8,10,11,12,13];sites=[c[j]for j in ids]
 def weights(order):
  q=[z]*14
  for j,i in enumerate(ids):q[i]=cardinal(sites,j,order)
  return q
 w3=weights(3);q0=weights(2);d5=[cs(5)*dot(rr,[prod([x]*4)for x in c])-prod([x]*5)for rr,x in zip(old,c)];split=d5[9]-d5[8];assert sign(split)
 for w in (w3,q0):w[9]=-dot(w[:11],d5)/split;w[8]=w[8]-w[9]
 assert sign(w3[13]);w4=[w3[i]*(o-c[i])/cs(4)for i in range(13)];assert sign(w4[12])
 # Prove shape for all grade-five primitive errors on old dirty *active* sites,
 # not just the bush. Their exact source rank is one and the only change at
 # grade five is the common scale and the eleventh residual multiplier.
 B=[]
 for i,n in enumerate(k.ns):
  if n==5:B.append([k.add(k.Eh[i][j],k.neg(g.feprod([g.cr[j]]*5)))for j in range(6,11)])
 assert len(k.echelon(B)[0])==1
 # Through grade four every active old site is exact.
 for i,n in enumerate(k.ns):
  if n<=4:
   assert all(k.Eh[i][j]==g.feprod([g.cr[j]]*n)for j in [0]+list(range(6,11)))
 for n,expected in [(2,[1]),(3,[1,2]),(4,[1,2,3,4,5])]:
  d=[k.add(k.mul(k.rat(n),k.dot(rr,[g.feprod([g.cr[j]]*(n-1))for j in range(len(rr))])),k.neg(g.feprod([g.cr[i]]*n)))for i,rr in enumerate(k.A[:11])]
  assert [j for j,y in enumerate(d)if y!=k.Z]==expected
 assert len(set(g.cr[:9]+g.cr[10:11]))==10
 L=[-x for x in read(co[9],False)]+[o,z];M=[-x for x in read(co[10],False)]+[z,o]
 target=[199,194,196,132,129]
 def errs(params):
  e,h,j=map(cs,params);A=[v.copy()for v in A12]
  A[10]=[v+e*l for v,l in zip(A[10],L)];A[11]=[v+h*l+j*m for v,l,m in zip(A[11],L,M)]
  for i,r,pr in [(12,w4,r5),(13,w3,w4)]:
   A.append([(pr[j]-plus(r[k]*A[k][j]for k in range(j+1,i)))/r[i] for j in range(i)])
  V=catalogue(A,8);return [cs(k.ns[i]*(k.ns[i]+1)*(k.ns[i]+2))*dot(q0,V[i])-o for i in target]
 c0=errs([0,0,0]);c1=errs([1,0,0]);c2=errs([0,1,0]);c3=errs([0,0,1]);c4=errs([1,0,1])
 M5=[[y-x,z0-x,w-x,v-y-w+x,x]for x,y,z0,w,v in zip(c0,c1,c2,c3,c4)];certificate=det(M5)
 if br:assert certificate.hi< -30000*g.U and certificate.lo>-45000*g.U
 else:assert certificate.lo>6_000_000*g.U and certificate.hi<8_000_000*g.U
 print('chronology',br,'first12 dense6 rank12; nonzero true rooted augmented determinant', (certificate.lo//g.U,certificate.hi//g.U+1),'on all real roots inside the fixed box.',flush=True)
if __name__=='__main__':run(0);run(1)
