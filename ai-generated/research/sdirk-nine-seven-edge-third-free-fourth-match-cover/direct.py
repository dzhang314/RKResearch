"""Independent literal primitive integrals, prefix taps and seven-feature cardinal reconstruction."""
from pathlib import Path
from itertools import combinations
from flint import nmod_poly as P,fmpz_mod_poly_ctx as PC,fq_default_ctx as FC
import json
def dot(a,b):return sum(v*w for v,w in zip(a,b))
def mul(a,b):return [sum(a[i]*b[k-i]for i in range(max(0,k+1-len(b)),min(k+1,len(a))))for k in range(len(a)+len(b)-1)]
def fac(a):
 f=[1]
 for x in a:f=mul(f,[-x,1])
 return f
def ev(p,a):
 y=0
 for v in reversed(p):y=y*a+v
 return y
def elim(a,b=None):
 A=[list(r)+([w]if b is not None else [])for r,w in zip(a,b if b is not None else [0]*len(a))]
 n=len(a[0]);i=0;ks=[]
 for j in range(n):
  k=next((l for l in range(i,len(A))if A[l][j]!=0),None)
  if k is None:continue
  A[k],A[i]=A[i],A[k];v=A[i][j];A[i]=[l/v for l in A[i]]
  for k in range(len(A)):
   if k!=i and A[k][j]!=0:
    v=A[k][j];A[k]=[l-v*g for l,g in zip(A[k],A[i])]
  ks.append(j);i+=1
 if b is None:return i
 assert i==n and all(r[-1]==0 for r in A[i:]);return [A[j][-1]for j in range(n)]
def det(A):
 if len(A)==1:return A[0][0]
 return sum((-1)**j*x*det([a[:j]+a[j+1:]for a in A[1:]])for j,x in enumerate(A[0]))
def inz(p):return sorted(int(v)for v,e in (P([-1,-2,1],p)).roots())[0]
class Model:
 def __init__(self,F,p,q):
  self.F=F;self.u=F(inz(p));self.v=2-self.u;self.q=F(q);self.I=7*self.q;self.T=self.I+2;self.one=F(1);self.zero=F(0);self.L=[[self.one]]
  for j in range(7):self.L.append(self.op(self.L[-1]))
  self.mm=[[self.integration(k,[self.zero]*j+[self.one])for j in range(9-k)]for k in range(8)]
 def primitive(self,f):
  g=[self.zero]+[x/(j+1)for j,x in enumerate(f)];g[0]=-ev(g,-1);return g
 def op(self,f):
  f=[self.F(x)if isinstance(x,int)else x for x in f];g=self.primitive(f);return [v-(f[j]if j<len(f)else 0)for j,v in enumerate(g)]
 def integration(self,n,f):
  for i in range(n):f=self.op(f)
  return ev(self.primitive(f),self.T-1)/self.T
 def mu(self,n,f):assert len(f)<=len(self.mm[n]);return dot(self.mm[n],f)
 def card(self,n,hs):return elim([[x**j for x in hs]for j in range(len(hs))],[self.mm[n][j]for j in range(len(hs))])
 def old(self,z):return [self.u,self.v,2*self.q,z,3*self.q]
def prefix(m,z,case,xx):
 o=m.old(z);u,v,t,z,c=o;h=o[case];R4=[m.zero]+m.card(4,o);R5=[m.zero]+m.card(5,o[:3])+[m.zero,m.zero];Fc=m.mm[7][0]/R4[-1];V=fac(o[:4]);L3=m.L[3];D=m.F
 def pole(s):return m.mu(3,mul(fac([h,s]),L3))-(c-h)*Fc/ev(V,c)*m.mu(3,mul(V,[-s,m.one]))
 v0=pole(m.zero);sl=pole(m.one)-v0;s=-v0/sl
 if s in o or 4*m.q in (h,s):raise ValueError("nonphysical test collision")
 mass=m.card(3,o+[s]);ww=mass[:5]+[m.one/xx,mass[-1]];ww[case]-=ww[5]
 if ww[-1]==0:raise ValueError('lost extremal read')
 hlist=[m.zero]+o+[h,s];W3=[m.zero]+ww;N=[[m.zero]*8 for _ in range(8)];N[1][0]=u;N[2][0]=v
 y=lambda a:(a*a-2*a-1)/2
 for i in(3,4,5):
  a=hlist[i];ct=Fc/y(t)if i==5 else m.zero;fc=ct*y(t)
  N[i][:3]=elim([[m.one]*3,[m.zero,u,v],[m.zero,u*u,v*v]],[a-ct,y(a)-ct*t,(fc+a*y(a))/2-ct*t*t]);N[i][3]=ct
 for j in range(6):
  d=R4[j]-sum(W3[i]*N[i][j]for i in range(6));e=((m.I+3*hlist[j])*R4[j]-R5[j])/4-sum(hlist[i]*W3[i]*N[i][j]for i in range(6))
  N[6][j]=(s*d-e)/((s-h)*ww[5]);N[7][j]=(e-h*d)/((s-h)*ww[6])
 assert [sum(row)for row in N]==hlist
 f=[m.one]*8
 for j in range(4):
  f=[dot(row,f)for row in N]
  if j==2:f3=f[1:];assert f3[4]==Fc
 f4=f[1:];assert f4[5]!=0 and f4[6]!=0
 hs=hlist[1:];cols=[[a**j for a in hs]for j in range(4)]+[f3,[a*w for a,w in zip(hs,f3)],f4];mods=[[m.zero]*j+[m.one]for j in range(4)]+[L3,[m.zero]+L3,m.L[4]];co=elim(list(zip(*cols)),[-a**4 for a in hs]);pr=[m.zero]*4+[m.one]
 for d,f in zip(co,mods):
  for j,v in enumerate(f):pr[j]+=d*v
 assert m.mu(2,pr)==0
 Dy,Y=[m.mu(2,[m.zero]*j+pr)for j in(1,2)]
 return hs,ww,f3,cols,mods,Dy,Y
def read(m,head,case,tau):
 hs,w,f,cols,prof,D,Y=head;S=[tau,-Y,D];W=elim(cols,[m.mu(2,mul(S,pr))for pr in prof]);raw=[]
 for h,wi,fi,a in zip(hs,w,f,W):
  hh=m.I-h;L=ev(m.L[2],hh);d=ev(S,h);G=fi-ev(m.L[3],h);v=(2*hh-(hh-4)*L)*a+3*L*d*wi;raw.append([v,hh*v,4*hh*a*G,G*((hh-4)*a-3*d*wi)])
 idx=[k for k in range(5)if k!=case]+[6]
 return [raw[i]for i in idx],[v/w[5]for v in raw[5]],W
def doubled(m,entry):
 v=fac([m.u,m.v,2*m.q,3*m.q]);z=m.mu(3,[m.zero]+v)/m.mu(3,v);assert z==m.F(entry['z']);o=m.old(z);Fc=m.mm[7][0]/m.card(4,o)[-1];out=[]
 for r,s in combinations(o,2):
  allh=o+[r,s];A=[[a**j for a in allh]+[m.zero]*2 for j in range(6)]+[[m.zero]*4+[Fc*o[-1]**j,m.zero,m.zero,r**j,s**j]for j in range(3)]
  rhs=m.mm[3][:6]+[m.mu(3,[m.zero]*j+m.L[3])for j in range(3)];a=elim(A);b=elim([list(row)+[v]for row,v in zip(A,rhs)]);assert b>a;out.append((a,b))
 return out
def cover():
 data=json.loads(Path(__file__).resolve().with_name('fibre-data.json').read_text())
 for ps,ob in sorted(data.items(),key=lambda v:int(v[0])):
  p=int(ps);q=ob['q'];F=FC(modulus=PC(p)([0,1]),fq_type='FQ_NMOD');model=Model(F,p,q);print('literal two-match scalar+F3 linear rank pairs',p,doubled(model,ob['double']))
  for c,table in enumerate(ob['cases']):
   raw=table['raw'];tot=0
   for za in range(1,p):
    z=F(za)
    if z in (model.u,model.v,2*model.q,3*model.q):continue
    try:head=prefix(model,z,c,F(3));assert head[5]!=0
    except(ValueError,ZeroDivisionError,AssertionError):continue
    # Each healthy row differs from the cleared symbolic one by a nonzero factor independent of tau.
    A=[(int(t),read(model,head,c,F(t))[0])for t in range(6)]
    good=True
    for f,ix in zip(raw,combinations(range(5),4)):
     literal=[det([M[i]for i in ix])for _,M in A];orig=[ev([ev([F(j)for j in cf],z)for cf in f],F(t))for t,M in A]
     pivot=next((i for i in range(6)if literal[i]!=0 and orig[i]!=0),None)
     if pivot is None:good=False;break
     assert all(y*orig[pivot]==x*literal[pivot]for y,x in zip(literal,orig))
    if good:tot+=1
    if tot==20:break
   assert tot==20;print('literal complete quartic projective checks',p,'matched index',c,'five distinct genuine minors on',tot,'independent eight-row prefixes')
if __name__=='__main__':cover()
