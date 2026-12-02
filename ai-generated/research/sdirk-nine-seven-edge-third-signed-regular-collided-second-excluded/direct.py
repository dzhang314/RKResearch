"""Literal individual five-row and strict eight-row reconstruction in both fourth orientations."""
from pathlib import Path
from algebra import model
from itertools import combinations
import json
from flint import nmod_poly as P,fmpz_mod_poly_ctx as PC,fq_default_ctx as FC,fq_default_poly_ctx as QC
here=Path(__file__).resolve().parent
def split(K,f,pi,C):
 O=K(0);I=K(1);roots=[z for z,e in QC(K)([pi,C,I]).roots()]
 if roots:
  assert len(roots)==2
  return (lambda v:v if isinstance(v,type(O))else K(v)),roots
 class Pair:
  def __init__(self,a=0,b=None):
   if isinstance(a,Pair):self.a,self.b=a.a,a.b
   else:self.a,self.b=(a if isinstance(a,type(O))else K(a)),(O if b is None else b if isinstance(b,type(O))else K(b))
  def __add__(self,v):v=Pair(v);return Pair(self.a+v.a,self.b+v.b)
  __radd__=__add__
  def __neg__(self):return Pair(-self.a,-self.b)
  def __sub__(self,v):return self+-Pair(v)
  def __rsub__(self,v):return Pair(v)+(-self)
  def __mul__(self,v):v=Pair(v);return Pair(self.a*v.a-pi*self.b*v.b,self.a*v.b+self.b*v.a-C*self.b*v.b)
  __rmul__=__mul__
  def __truediv__(self,v):
   v=Pair(v);n=v.a*v.a-C*v.a*v.b+pi*v.b*v.b;assert n!=O;return self*Pair((v.a-C*v.b)/n,-v.b/n)
  def __pow__(self,n):
   a=self;b=Pair(1)
   while n:
    if n%2:b=b*a
    if n>1:a=a*a
    n//=2
   return b
  def __eq__(self,v):v=Pair(v);return self.a==v.a and self.b==v.b
 t=Pair(O,I);return Pair,[t,-Pair(C)-t]
def solve(A,b,O):
 a=[list(r)+[v]for r,v in zip(A,b)];n=len(b)
 for j in range(n):
  k=next(k for k in range(j,n)if a[k][j]!=O);a[j],a[k]=a[k],a[j];w=a[j][j];a[j]=[v/w for v in a[j]]
  for k in range(n):
   if k!=j:
    d=a[k][j];a[k]=[x-d*y for x,y in zip(a[k],a[j])]
 return [v[-1]for v in a]
def replay(p,qv,uv,entry,tr):
 f=P(entry['f'],p);K=FC(modulus=PC(p)(entry['f']),fq_type='FQ_NMOD');z=K(list(map(int,P([0,1],p)%f)));fe=lambda vs:sum((K(v)*z**j for j,v in enumerate(vs)),K(0));tau,pi,C,k=map(fe,entry['co']);m=fe(tr['m']);want=fe(tr['gram']);F,roots=split(K,f,pi,C);O,I=F(0),F(1);q,u=F(qv),F(uv);c=3*q;v=2-u;T=7*q+2;t=2*q;m=F(m);tau=F(tau);kap=F(k)
 ev=lambda f,h:sum((a*h**j for j,a in enumerate(f)),O)
 def mul(f,g):
  v=[O]*(len(f)+len(g)-1)
  for a,b in enumerate(f):
   for n,j in enumerate(g):v[a+n]+=b*j
  return v
 def prod(f):
  g=[I]
  for t in f:g=mul(g,[-t,I])
  return g
 def h(f):
  g=[O]+[a/(j+1)for j,a in enumerate(f)];g[0]=-ev(g,-I);return g
 def n(f):
  g=h(f);return [v-(f[j]if j<len(f)else O)for j,v in enumerate(g)]
 def mu(j,f):
  for _ in range(j):f=n(f)
  return ev(h(f),T-1)/T
 L=[[I]]
 for _ in range(4):L.append(n(L[-1]))
 l=mu(7,[I]);hull=prod([u,v,c]);y=mu(4,[O]+hull)/mu(4,hull);old=[u,v,c,y,c];H=[O]+old;features=[[h**j for h in old]for j in range(4)]+[[O,O,O,O,I/m]];models=[[O]*j+[I]for j in range(4)]+[L[3]]
 r4=[O]+solve(features,[mu(4,f)for f in models],O);assert r4[5]==m*l;Y=lambda h:ev(L[2],h);wx=l*(y-t)/((y-c)*Y(c));wy=l*(t-c)/((y-c)*Y(y));wf=solve([[I,I],[u,v]],[mu(5,[I])-wx-wy,mu(5,[O,I])-wx*c-wy*y],O);r5=[O]+wf+[wx,wy,O]
 for r,s in (roots,roots[::-1]):
  E=prod([r,s]);ae=solve(features,[mu(3,mul(E,f))for f in models],O);wold=[v/ev(E,h)for h,v in zip(old,ae)];w4=solve([[I,I],[r,s]],[(mu(3,[O]*j+[I])-sum((w*h**j for w,h in zip(wold,old)),O))for j in range(2)],O);assert all(z!=O for z in w4)
  N=[[O]*8 for _ in range(8)];N[1][0]=u;N[2][0]=v
  for j in (3,4,5):
   h0=H[j];cs=[]if j!=5 else [wx/r4[5],wy/r4[5]];bc=sum((z*Y(h)for z,h in zip(cs,(c,y))),O)
   N[j][:3]=solve([[I,I,I],[O,u,v],[O,u*u,v*v]],[h0-sum(cs,O),Y(h0)-sum((z*h for z,h in zip(cs,(c,y))),O),(bc+h0*Y(h0))/2-sum((z*h*h for z,h in zip(cs,(c,y))),O)],O)
   if cs:N[j][3:5]=cs;assert bc==I/m
  r3=[O]+wold+w4
  for j in range(6):
   a=r4[j]-sum((r3[i]*N[i][j]for i in range(6)),O);z=((7*q+3*H[j])*r4[j]-r5[j])/4-sum((H[i]*r3[i]*N[i][j]for i in range(6)),O)
   N[6][j]=(s*a-z)/((s-r)*w4[0]);N[7][j]=(z-r*a)/((s-r)*w4[1])
  Hs=old+[r,s];assert [sum(v,O)for v in N]==[O]+Hs
  Vf=[I]*8
  for j in range(4):
   Vf=[sum((z*a for z,a in zip(row,Vf)),O)for row in N]
   if j==2:f3=Vf[1:]
  f4=Vf[1:];assert f3[:5]==[O,O,O,O,I/m]
  B=[[h**j for h in Hs]for j in range(4)]+[f3,[h*z for h,z in zip(Hs,f3)],f4];md=[[O]*j+[I]for j in range(4)]+[L[3],[O]+L[3],L[4]]
  co=solve(list(map(list,zip(*B))),[-h**4 for h in Hs],O);k0=[O]*4+[I]
  for d,f0 in zip(co,md):
   for j,a in enumerate(f0):k0[j]+=d*a
  assert mu(2,k0)==O;D=mu(2,[O]+k0);Y0=mu(2,[O,O]+k0);S=[tau,-Y0,D];ww=solve(B,[mu(2,mul(S,f))for f in md],O);rg=[w/ev(S,h)for w,h in zip(ww,Hs)]
  # Independently read every new signed-cubic and signed-quartic phase from the true strict prefix.
  cc=[];qq=[]
  for hh,w,rr3,z3,z4,rr4 in zip(Hs,ww,r3[1:],f3,f4,r4[1:]+[O,O]):
   ll=7*q-hh;L2=ev(L[2],ll);sv=ev(S,hh);V=(2*ll-(ll-4)*L2)*w+3*L2*sv*rr3;U=4*ll*w+kap*((ll-4)*w-3*sv*rr3);cc.append([V,ll*V,(z3-ev(L[3],hh))*U]);qq.append([V,ll*V,ll*ll*V,2*ll*(2*L2+kap)*sv*rr4-ev(L[4],ll)*U,(z4-ev(L[4],hh))*U])
  def reading(z):return [[ev(E,Hs[ix])*sum((z[j][k]for j in members),O)for k in range(len(z[0]))]for ix,members in ((0,[0]),(1,[1]),(2,[2,4]),(3,[3]))]
  def mark(z,j):return [sum((h**j*rr[k]for h,rr in zip(Hs,z)),O)for k in range(len(z[0]))]
  cc0=reading(cc)+[mark(cc,1),mark(cc,2)];qq0=reading(qq)+[[ev(E,c)*b/m for b in qq[4]],mark(qq,0),mark(qq,1)]
  pred=model(q,u,F,lambda w:I/w)(tau,E,kap);assert cc0==pred[0] and qq0==pred[1]
  pm=[[I]*7,Hs,f3];mods=[[I],[O,I],L[3]];G=[[mu(2,mul(a,b))-sum((w*v*z for w,v,z in zip(rg,pm[i],pm[j])),O)for j,b in enumerate(mods)]for i,a in enumerate(mods)]
  a,b,c0=G;dd=a[0]*(b[1]*c0[2]-b[2]*c0[1])-a[1]*(b[0]*c0[2]-b[2]*c0[0])+a[2]*(b[0]*c0[1]-b[1]*c0[0])
  assert dd==F(want)and dd!=O
 return 2 if getattr(F,'__name__','')=='Pair'else 1
def main():
 aa=json.loads((here/'carrier.json').read_text());bb=json.loads((here/'fibres.json').read_text())
 for ps,cc in sorted(aa.items(),key=lambda z:int(z[0])):
  ds=[(len(a['f'])-1,replay(int(ps),cc['q'],cc['u'],a,b))for a,b in zip(cc['parts'],bb[ps])];print('five individual old rows, strict N through fourths, seven-feature fifth product, both fourth orders and exact nonzero direct Gram',ps,ds)
if __name__=='__main__':main()
