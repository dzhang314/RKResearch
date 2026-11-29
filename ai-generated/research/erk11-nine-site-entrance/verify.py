from fractions import Fraction as F
from math import prod,factorial
class K:
 __slots__=('a','b',)
 def __init__(self,a=0,b=0):self.a,self.b=F(a),F(b)
 def __bool__(self):return self.a!=0 or self.b!=0
 def __repr__(self):return str(self.a)+'+'+str(self.b)+'w' if self.b else str(self.a)
 def __eq__(self,o):return self.a==o.a and self.b==o.b if isinstance(o,K)else self.b==0 and self.a==o
 def __add__(self,o):
  if isinstance(o,K):return K(self.a+o.a,self.b+o.b)
  return K(self.a+o,self.b)
 __radd__=__add__
 def __neg__(self):return K(-self.a,-self.b)
 def __sub__(self,o):return self+(-o)
 def __rsub__(self,o):return o+(-self)
 def __mul__(self,o):
  if isinstance(o,K):
   if not self or not o:return K()
   bd=self.b*o.b
   return K(self.a*o.a-4*bd,self.a*o.b+self.b*o.a+6*bd)
  return K(self.a*o,self.b*o)
 __rmul__=__mul__
 def __truediv__(self,o):
  if isinstance(o,K):
   d=o.a*(o.a+6*o.b)+4*o.b**2
   return (self*K(o.a+6*o.b,-o.b))/d
  return K(self.a/o,self.b/o)
 def __rtruediv__(self,o):return K(o)/self
 def __pow__(self,n):
  if not n:return K(1)
  if n<0:return 1/self**(-n)
  q=self**(n>>1);return q*q*self if n&1 else q*q
 def __float__(self):return float(self.a)+(3-5**.5)*float(self.b)
O=K(1);Z=K();W=K(0,1)
from pathlib import Path
import sys,json
sys.path.insert(0,str(Path(__file__).resolve().parent/'../erk11-fifteen-aligned-pair'))
from trees import catalog
from circuit import H,ev,deriv,polynomial,cardinal,coefficient
def Q(a,b=1):return K(F(a,b))
def head(w=W):
 return [[],[Q(2,3)],[Q(1,4),Q(3,4)],[O,-3*O,4*O],[-O,6*O,-4*O,O],
 [w*(4*w*w-13*w+12)/12,-3*w*w*(w-2)/4,w*w*(w-1)/3,-w*w*(w-3)*(w-1)/12,w*w*(w-2)*(w-1)/12],[(4*w**3-27*w*w+38*w-12)/12,-3*w*(w*w-6*w+4)/4,w*(w*w-6*w+2)/3,-w*(w-1)*(w*w-6*w+6)/12,w*(w-4)*(w-1)**2/12,O]]
def profiles(A,n):
 T,S=catalog(n);R=[];J=[]
 for t,k in zip(T,S):
  r=[prod((J[j][i]for j in t),start=O)for i in range(len(A))];R.append(r)
  J.append([k*sum((v*u for v,u in zip(r,row)if v and u),Z)for row in A] if k<n else [])
 return T,S,R
def rank(rows):
 p={};ids=[]
 for i,row in enumerate(rows):
  a=list(row)
  for j in range(len(a)):
   if not a[j]:continue
   if j not in p:p[j]=[x/a[j]if x else Z for x in a];ids.append(i);break
   e=a[j];a=[x-e*y if y else x for x,y in zip(a,p[j])]
 return len(p),ids
def dot(a,b):return sum((x*y for x,y in zip(a,b)if x and y),Z)
def projectfull():
 A=head();T,S,R=profiles(A,7);c=list(map(sum,A));D=[[x-y**(k-1)for x,y in zip(r,c)]for r,k in zip(R,S)]
 for n in [5,6,7]:
  ids=[i for i,k in enumerate(S)if k<=n];print('head',n,rank([D[i] for i in ids]),rank([R[i]for i in ids]),'first row7 defect',[i for i in ids if D[i][-1]][:4],flush=True)
 return
def base():
 z=Q(1,5); h=z/W
 sites=[Z,z,Q(1,9),Q(2,7),Q(4,9),Q(5,8),Q(3,4),Q(8,9),Q(6,7)]
 x=sites[2:];r=x[0]
 A=[[h*z for z in row]for row in head()]
 P=[[Z]+[coefficient(z,W,Q)for z in rr]for rr in H['B']];Pd=[deriv(p,Q)for p in P]
 Lstar=[Z,Z,Q(5,4)*W,-Q(5,12)*(3*W+2),Q(5,16)*(W+3),-Q(1,4)]
 lp=deriv(Lstar,Q)
 G=W**2*(W-1)*(W**3-2*W**2-14*W+32)/(24*(W-2))
 # X times the fourth monic Jacobi polynomial for weight X(1-X).
 pp=[Z,Q(1,42),-Q(1,3),Q(4,3),-2*O,O]
 g=ev(Lstar,r/h)
 zz=(g*r*ev(pp,z)-G*z*ev(pp,r))/(g*ev(pp,z)-G*ev(pp,r))
 kap=G*(z-zz)/ev(pp,z)
 assert zz not in sites
 L=[kap*ev(pp,t)/(t-zz)for t in sites]
 assert L[1]==G and L[2]==g
 ca=[polynomial(sites[:i]+sites[i+1:],Q)for i in range(9)]
 om=[1/ev(pol,s)for pol,s in zip(ca,sites)]
 b=[]
 for m in range(1,5):
  b8=[u*cardinal(p,m,Q)for u,p in zip(om,ca)]
  d=-dot(b8,L)/dot(om,L)
  b.append([u+d*o for u,o in zip(b8,om)])
 for m,q in enumerate(b):
  for j in range(3 if m<3 else 2):assert not dot(q,[c**j*l for c,l in zip(sites,L)])
  for j in range(8):assert dot(q,[c**j for c in sites])==Q(factorial(j),factorial(j+m+2))
 B=[[Z for j in range(i)]for i in range(7)]
 for i in range(1,7):
  for j in range(1,i):B[i][j]=Q((i+1)*(2*j+1)%7-3,19+i+j)
  B[i][0]=(h*(ev(Lstar,x[i]/h)-L[i+2])-sum((B[i][j]*ev(lp,x[j]/h)for j in range(1,i)),Z))/ev(lp,r/h)
 for i,t in enumerate(x):
  row=[h*ev(p,t/h)-sum((B[i][j]*ev(dp,x[j]/h)for j in range(i)),Z)for p,dp in zip(P,Pd)]
  A.append(row+B[i])
 return A,b,L,om,zz,sites,pp
def det(m):
 a=[r.copy() for r in m];v=O
 for i in range(len(a)):
  j=next(j for j in range(i,len(a))if a[j][i])
  if i!=j:a[i],a[j]=a[j],a[i];v=-v
  v=v*a[i][i]
  for j in range(i+1,len(a)):
   t=a[j][i]/a[i][i];a[j]=[x-t*y for x,y in zip(a[j],a[i])]
 return v
def fmt(q):return [str(q.a),str(q.b)]
def check():
 A,b,L,om,zz,sites,pp=base();T,S,R=profiles(A,8);c=list(map(sum,A));idx=[0,6,7,8,9,10,11,12,13]
 assert [c[i] for i in idx]==sites and zz not in sites and ev(pp,zz) and all(all(row)for row in b[:3])
 for n,J in zip(S,R):
  if n>6:break
  D=[x-y**(n-1)for x,y in zip(J,c)];E=2*D[3]+D[4]
  assert all(D[js]==Ls*E for js,Ls in zip(idx,L))
 flats=[i for i,t in enumerate(T)if all(S[j]<=5 for j in t)]
 nums=[]
 for k,q in enumerate(b[:3],1):
  good=[i for i,(r,n) in enumerate(zip(R,S))if dot(q,[r[j]for j in idx])==Q(factorial(n-1),factorial(n+k))]
  assert good==flats and len(good)==112 and len(T)-len(good)==88
  nums.append(len(good))
 ell1=lambda j:Q(factorial(j),factorial(j+2))
 for j in range(4):assert not sum((z*ell1(i+j)for i,z in enumerate(pp)),Z)
 lam=[o*(x-zz) for o,x in zip(om,sites)]
 defects=[]
 for k in (1,2):
  D=[q*(1-x)-(k+1)*p for x,q,p in zip(sites,b[k-1],b[k])]
  assert D[0] and all(x==D[0]*l/lam[0] for x,l in zip(D,lam))
  defects.append(D[0]/lam[0])
 ids=[i for i,n in enumerate(S)if n<=6]
 ix=rank([R[i][:12]for i in ids])[1]
 assert len(ix)==11
 phys=[R[i][:12]for i in ix]
 js=rank([[a[i]for a in phys]for i in range(12)])[1]
 delta=det([[R[i][j]for j in js]for i in ix]);assert delta
 jr=rank([R[i][:12]+[O if S[i]==k else Z for k in range(1,7)]for i in ids])[0]
 assert jr==11
 fs=[i for i,t in enumerate(T)if S[i]<=7 and all(S[j]<=5 for j in t)]
 r13=rank([R[i][:13]for i in fs])[0];assert r13==13
 data={'field':'w^2-6w+4=0; field elements [a,b] mean a+b*w','sites':[fmt(x)for x in sites],'pole':fmt(zz),'leakage':list(map(fmt,L)),'stage7_extra_site_masses':[fmt(q[1])for q in b[:3]],'alignment_multiplier':[fmt(x)for x in defects],'lambda':list(map(fmt,lam)),'size6_tree_minor_0_based':ix,'size6_physical_minor_1_based':[j+1 for j in js],'size6_minor_determinant':fmt(delta),'flat_graded_tree_ids_0_based':flats}
 f=Path(__file__).with_name('literal.json')
 if '--emit' in sys.argv:f.write_text(json.dumps(data,indent=2)+'\n')
 assert json.loads(f.read_text())==data
 print('Actual row 7 and seven subsequent high stages have the same exact tree leakage profile through grade six. All nine masses live for each shift; both alignment-defect multiples nonzero at every supported site.')
 print('112 flat and 88 nonflat trees through eight; exact payouts per shift:',nums,'(no nonflats paid by this literal).')
 print('First 12 physical and joint rank through six =',len(ix),jr,'; tree minor',ix,'physical coordinates',[j+1 for j in js],'; full exact determinant in literal.json.')
 print('First 13 physical rank through seven already on flat trees:',r13)
if __name__=='__main__':check()
