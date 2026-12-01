"""Two exact physical midpoint polynomials and complete original number field."""
from pathlib import Path
from importlib.machinery import SourceFileLoader
from flint import fmpq_mpoly_ctx as CQ,fmpz_mpoly_ctx as CZ,fmpq as Q,fmpz_poly as Z,fmpq_poly as QQ,nmod_poly as F
from math import lcm,prod
from functools import reduce
from hashlib import sha256
import sys,json
D=Path(__file__).resolve().parent;O=D.parent;S=SourceFileLoader('halfClockSource',str(O/'sdirk-eight-depth-nine-rank-loss-three-vertical-curves/source.py')).load_module();q=S.q
sys.path.insert(0,str(O/'sdirk-eight-depth-nine-clock-rank-three'))
import fourth as ft
C=CQ.get(('u','v'));u,v=C.gens();g=Q(1,2)
T=CZ.get(('u','v'));U,V=T.gens()
def intpol(a):
 d=a.to_dict();l=lcm(*(int(x.denominator)for x in d.values()));z=T.from_dict({k:int(v*l)for k,v in d.items()});return pos(z)
def pos(z):return z//(z.content()if z.leading_coefficient()>0 else -z.content())
def swap(z):return T.from_dict({(j,i):v for(i,j),v in z.to_dict().items()})
def cut(z):
 z=intpol(z);H=[U,V,U-V]
 for s in(U,V):
  b=1+2*s-s*s;H.extend([s-1,s-2,b,4*s-b*(2-s),4*s**3-12*s*s+3*s+2])
 for h in H:
  while True:
   p,r=divmod(z,h)
   if not r.is_zero():break
   z=p
 return pos(z)
def sy(q):
 t=ZZ=CZ.get(('s','p'));s,p=t.gens();d=q.to_dict();n=max(q.degrees());h=[t.constant(2),s]
 for k in range(2,n+1):h.append(s*h[-1]-p*h[-2])
 assert all(d.get((j,i),0)==v for(i,j),v in d.items());z=sum(v*p**j*(1 if i==j else h[i-j])for(i,j),v in d.items()if i>=j);return pos(z)
def inputs():
 co,J=q.m.core(g,u,v);a=cut(co[0]*co[3]-co[1]*co[2]);G,qc,(hf,hr)=q.cical(g,u,v);e=cut(8*hf*qc[2]+3*hr*qc[0]);assert swap(a)==a and swap(e)==e
 f,h=map(sy,(a,e));assert [q.degrees()for q in(f,h)]==[(18,18),(8,8)];return f,h
def projections(f,h):
 r=f.resultant(h,1);d=r.to_dict();L=pos(Z([d.get((i,0),0)for i in range(r.degrees()[0]+1)]));assert L.degree()==144 and L.factor()[1]==[(L,1)];return L
def real(L):
 q=QQ(L);r=q.derivative();sg=lambda p:1 if p.leading_coefficient()>0 else -1;bs=[]
 while not q.is_zero():
  bs.append([sg(q)*(-1)**q.degree(),sg(q)])
  if r.is_zero():break
  t=-(q%r);q,r=r,(QQ(t.numer()//t.numer().content())if not t.is_zero()else t)
 v=[sum(x!=y for x,y in zip(a,a[1:]))for a in zip(*bs)];assert v==[101,43];return v
def factors(L):
 a=set(range(145));rows=[]
 for p in(1009,1013,1019,1031):
  z=F(list(map(int,L)),p);fs=z.factor()[1];assert z.degree()==144 and all(e==1 for f,e in fs);ks=sorted(h.degree()for h,e in fs);parts={0}
  for i in ks:parts|={k+i for k in parts}
  a&=parts;rows.append(ks)
 assert a=={0,144};print('four degree-preserving complete finite factor-degree patterns',rows,'exclude every proper original factor degree',flush=True);return rows
def sigma(p,ss,L,f,h):
 leg=F(list(map(int,L)),p);assert leg.degree()==144 and not leg(ss)and leg.derivative()(ss)
 def at(z):
  dd=z.to_dict();return F([sum(int(v)*pow(ss,int(i),p)for(i,j),v in dd.items()if j==k)%p for k in range(z.degrees()[1]+1)],p)
 a,b=map(at,(f,h));assert (a.degree(),b.degree())==(18,8);t=a.gcd(b);assert t.degree()==1;return -int(t[0])*pow(int(t[1]),-1,p)%p
def root(p,ss,pi):
 K=ft.oldf.FF(p,1);R=ft.oldf.PairRing(K,K(ss),K(pi));u=R(K(0),K(1));v=R(ss)-u;g=R(pow(2,-1,p));guards=[u-v]
 for s in(u,v):
  b=1+2*s-s*s;guards.extend((s,s-1,s-2,b,4*s-b*(2-s),4*s**3-12*s*s+3*s+2))
 assert all(y.unit()for y in guards);return K,R,u,v,g
def residual(p,ss,pi):
 K,R,u,v,g=root(p,ss,pi);c,J=q.m.core(g,u,v);s,qq,hh=q.cical(g,u,v);assert c[0].unit()and qq[0].unit()and qq[1].unit()and s.is_zero()
 x=c[1]/(g*c[0]);B=qq[2]/qq[1];f=ft.coeff(g,u,B);y=sum((c*x**i for i,c in enumerate(f)),R(0));assert y.unit();print('complete original-field place',p,ss,pi,'finite fourth norm',int(y.nr()),flush=True);return [int(y.a),int(y.b)]
def main():
 f,h=inputs();L=projections(f,h);print('fixed original symmetric bidegrees',f.degrees(),h.degrees(),'entire irreducible degree',L.degree(),'coefficient bits',max(abs(int(c)).bit_length()for c in L),'Sturm variations',real(L),'58 real roots',flush=True);pat=factors(L);out=[]
 for p,ss in((1009,477),(1019,260)):
  pi=sigma(p,ss,L,f,h);out.append([p,ss,pi,residual(p,ss,pi)])
 return dict(L=list(map(int,L)),pat=pat,places=out)
if __name__=='__main__':
 s=json.dumps(main(),separators=(',',':'))+'\n';f=D/'controls.json'
 if '--emit'in sys.argv:f.write_text(s)
 else:assert f.read_text()==s
