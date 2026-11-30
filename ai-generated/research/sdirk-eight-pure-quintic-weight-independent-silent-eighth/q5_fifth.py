"""Derivative-free original fifth on each possible true fourth; no division by a possible common-root clock."""
from q5_source import *
sys.path.insert(0,str(root0/'sdirk-eight-silent-one-eight-reverse-live-quadratic-T-arithmetic-fifth-cross-zero'))
from fifth_graph import geometry
from flint import nmod_poly,fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx
from q5_direct import direct
from modular_receipt import TR,assemble
def norm3(q,a,X):
 assert q.degree()==3 and q[3]==1
 S=[(X**j*a)%q for j in range(3)];a,b,c=S
 return a[0]*(b[1]*c[2]-b[2]*c[1])+a[1]*(b[2]*c[0]-b[0]*c[2])+a[2]*(b[0]*c[1]-b[1]*c[0])
def check(name,p=1031,vt=279,vu=316):
 H,K4,O,G,T,m=go(name);Z=(geometry(name))[0][:4];assert (2*vt*vt-1)%p==0 and (vu**3-4*vu*vu-vu+2)%p==0;P0=lambda z:nmod_poly(z,p);B=fmpz_mod_poly_ctx(p)
 def tab(f):
  d={}
  for (i,j,g,r,s),c in f.to_dict().items():
   assert r==0;k=(s,g);d[k]=(d.get(k,0)+int(c.p)*pow(int(c.q),-1,p)*pow(vt,i,p)*pow(vu,j,p))%p
  return d
 def tab2(f):
  d={}
  for (i,j,g,r,s,y),c in f.to_dict().items():
   assert not r;k=(y,s,g);d[k]=(d.get(k,0)+int(c.p)*pow(int(c.q),-1,p)*pow(vt,i,p)*pow(vu,j,p))%p
  return d
 D=[tab(z) for z in (H,K4,O,T,m)];U0=list(map(tab2,Z));gg=tab(G);G=P0([gg.get((0,i),0) for i in range(G.degrees()[2]+1)]);print('true pure quintic node squarefree signed gamma full leading',name,p,G.degree(),G.gcd(G.derivative()).degree(),flush=True);bkt={};un=[];records=[];assert G.degree()==67 and G.leading_coefficient()==1 and G.gcd(G.derivative()).degree()==0
 for f,e in G.factor()[1]:
  d=f.degree();E=fq_default_ctx(modulus=B([int(c) for c in f.coeffs()]),var='g');C=fq_default_poly_ctx(E);X=C.gen();g=E.gen() if d>1 else E(-int(f[0]));one=E.one();zero=E.zero()
  def eval0(z):
   h={}
   for (s,j),c in z.items():h[s]=h.get(s,zero)+E(c)*g**j
   return C([h.get(i,zero) for i in range(max(h,default=-1)+1)])
  def eval2(z,s):
   h={}
   for (i,j,k),c in z.items():h[i]=h.get(i,zero)+E(c)*s**j*g**k
   return C([h.get(i,zero) for i in range(max(h,default=-1)+1)])
  h,k,o,T,m=map(eval0,D);assert k.degree()==4;rs=h.gcd(k).gcd(o)
  if rs.degree()!=1:un.append((d,'fourth degree',rs.degree()));continue
  s=-rs[0];kg,rem=divmod(k,X-s);assert rem.is_zero() and kg.degree()==3;ds,rem=divmod(h-h(s),X-s);assert rem.is_zero() and h(s).is_zero()
  ea,et,pa,pt=[eval2(z,s) for z in U0];TT=T(g*X);a=ea*ds+pa*TT;b=et*ds+pt*TT;zz=kg.gcd(a).gcd(b)
  if zz.degree():un.append((d,'fifth degree',zz.degree(),TT.gcd(zz).degree()))
  if not zz.degree():
   kg=kg/kg.leading_coefficient()
   u=next(w for j in range(4) if not (w:=norm3(kg,a+j*b,X)).is_zero())
   direct(E,C,g,s,vt,vu,name,T,m[0],k,a,b)
   records.append((f,int((u*k[4]).norm())))
  bkt[d]=bkt.get(d,0)+1
 print('actual fourth and fifth, true remaining monic cubic against both original tap rows',name,p,vt,vu,G.degree(),bkt,un,flush=True);assert not un and sum(f.degree() for f,_ in records)==G.degree();assemble(p,G,records,name,'literalFifth');return bkt,un
if __name__=='__main__':
 for p,t,u in ((1031,279,316),(1129,203,238)):
  for name in ('star','arithmetic'):check(name,p,t,u)
