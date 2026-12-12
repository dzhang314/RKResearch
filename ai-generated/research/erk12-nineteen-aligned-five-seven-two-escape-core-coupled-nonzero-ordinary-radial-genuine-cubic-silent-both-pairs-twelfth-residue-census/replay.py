from pathlib import Path
from hashlib import sha256
from contextlib import redirect_stdout
from io import StringIO
from functools import reduce

base=Path(__file__).resolve().parent.parent
source=base/'erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-both-pairs-eleventh-integral'
assert sha256((source/'SHA256SUMS').read_bytes()).hexdigest()=='d838380a9049d983c0cb707aed575c002e4937a838d7618efc0f99a3cafbdf1e'
assert sha256((source/'replay.py').read_bytes()).hexdigest()=='e35773f75087091899ea235f62652cb951d6fe255cdd16e12a8cda239a328cfa'
with redirect_stdout(StringIO()):
    old={'__file__':str(source/'replay.py')}
    definitions,closing=(source/'replay.py').read_text().split('\nfor d in main(29,2,7,17):',1)
    assert 'finite residue exclusion' in closing
    exec(compile(definitions,str(source/'replay.py'),'exec'),old)

class Biv:
 def __init__(self,x=0):
  self.c=[R(a)for a in x]if isinstance(x,(list,tuple))else [R(x)]
  while self.c and self.c[-1]==0:self.c.pop()
 def degree(self):return len(self.c)-1
 def __getitem__(self,i):return self.c[i]if i<len(self.c)else R(0)
 def __add__(self,b):
  if not isinstance(b,Biv):b=Biv(b)
  return Biv([self[i]+b[i]for i in range(max(len(self.c),len(b.c)))])
 __radd__=__add__
 def __neg__(self):return Biv([-a for a in self.c])
 def __sub__(self,b):return self+(-b if isinstance(b,Biv) else Biv(-b))
 def __mul__(self,b):
  if not isinstance(b,Biv):b=Biv(b)
  if not self.c or not b.c:return Biv()
  v=[R(0)]*(len(self.c)+len(b.c)-1)
  for i,p in enumerate(self.c):
   for j,q in enumerate(b.c):v[i+j]+=p*q
  return Biv(v)
 __rmul__=__mul__
 def __pow__(self,m):
  v=Biv(1)
  for _ in range(m):v=v*self
  return v
 def __call__(self,a):
  v=R(0)
  for y in reversed(self.c):v=v*a+y
  return v
 def deflate(self,root):
  assert self.degree()>=1
  ss=self.c[:];qq=[R(0)]*self.degree()
  for j in range(self.degree(),0,-1):
   qq[j-1]=ss[j];ss[j-1]+=root*ss[j]
  assert ss[0]==0
  return Biv(qq)
 def projective(self,n,d):
  return sum((a*n**i*d**(self.degree()-i)for i,a in enumerate(self.c)),R(0))

def common(a):return reduce(lambda x,y:x.gcd(y),a)
def factor_degrees(a):return sorted(f.degree()for f,e in a.factor()[1]for _ in range(e))
def constant(poly):
 return Biv([poly[i]for i in range(poly.degree()+1)])

def census():
 global R
 for d in old['main'](29,2,7,17):
  F,R,xi=d['FF'],d['R'],d['xx'];z=R.gen();X=Biv([0,1])
  h,L=d['Hg'],d['La']
  Q,Qs,g,R0,R1,Ru,j,P,m=[d[n]for n in ('Q','Qs','Vp','R0','R1','Ru','j','PP','m')]
  def bb(n,h):
   n2,n1,n0=[n[i]for i in [2,1,0]]
   h2,h1,h0=[h[i]for i in [2,1,0]]
   al,be,ga=n2*h1-n1*h2,n2*h0-n0*h2,n1*h0-n0*h1
   return Biv([be*z+ga,al*z+be])
  data=d['data'];n,a,e=data[0];n1,a1,e1=data[1]
  A=[(constant(aa)-ee)*h+constant(L)*nn for nn,aa,ee in data]
  B=[bb(nn,h)for nn,aa,ee in data]
  pq=(constant(a)-e)*B[1]-(constant(a1)-e1)*B[0]+constant(L)*bb(n1,n)
  assert [v.degree()for v in pq.c]==[2,2,1]
  p=pq.deflate(z)
  assert p.degree()==1
  ll0,ll1=p.c
  assert ll1.degree()==1 and ll0.degree()<=1 and ll0.gcd(ll1).degree()==0
  oldroot=(X-1)*(X-xi)*(X-z)
  qhat=X*(-3*Qs[0]/2)+(X-2)*Qs[1]
  rhat=constant(R0)*Q+constant(R1)*Qs[0]+constant(Ru)*Qs[1]+constant(j)*Qs[2]
  G=constant(g)
  Sg=G**2*Q-G*rhat-qhat*(constant(P)-constant(m)*G)
  Ms=Sg.deflate(F(1)).deflate(xi).deflate(z)
  assert Ms.degree()<=3
  sp=G*(2*Q)-rhat+qhat*constant(m)
  U=[ia**2*Ms-ia*ib*sp+oldroot*ib**2*Q for ia,ib in zip(A,B)]
  assert all(v.degree()<=5 for v in U)
  assert all(common([v(F(c)) if isinstance(c,int) else v(c)for v in A]).degree()==0 for c in (1,xi))
  DG=common([v(z)for v in A])
  gd=common([v(z)for v in U])
  gm=common([v.projective(-ll0,ll1)for v in U])
  while gm.gcd(ll1).degree()>0:gm=gm//gm.gcd(ll1)
  assert [factor_degrees(v)for v in (DG,gd,gm)]==[[3],[2,3,7],[1,1,1,1,2]]
  assert gd%DG==0 and gd.gcd(gm).degree()==0 and gd.gcd(gd.derivative()).degree()==0
  assert gm.gcd(gm.derivative()).degree()==0
  for v in (DG,gd,gm):
   assert v.gcd(Q*h*d['Dp']*ll1).degree()==0
  z0=-ll1[0]/ll1[1]
  top=[v[5](z0)for v in U]
  assert top[0]!=0
  print('tenth',xi,'twelfth-pole rejected at',z0,'by unit degree-five coefficient',top[0])
  print('true repeated eleventh can reduce only to',DG.monic())
  print('new twelfth: diagonal residues degrees',factor_degrees(gd),'Möbius residues degrees',factor_degrees(gm),'; disjoint and square/grade-seven/donor/rational denominators units')
  yield dict(d=d,F=F,R=R,xi=xi,z=z,h=h,L=L,A=A,B=B,p=p,U=U,DG=DG,gd=gd,gm=gm,ll0=ll0,ll1=ll1,Ms=Ms)
assert sum(1 for _ in census())==2
print('both clocks necessarily integral; finite residue candidates only, not excluded')
