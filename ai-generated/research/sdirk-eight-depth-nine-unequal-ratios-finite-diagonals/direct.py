"""Independent physical Lagrange interpolation and rooted-literal two-square determinants on every affine point."""
from pathlib import Path
from importlib.machinery import SourceFileLoader
from flint import fmpz_mpoly_ctx as ZZ,fmpz_mod_mpoly_ctx as MC,nmod_poly as F,fmpz_mod_poly_ctx as PC,fq_default_ctx as FF,fq_default_poly_ctx as FP
import json,hashlib
R=Path(__file__).resolve().parent;old=SourceFileLoader('pencilLiteral',str(R.parent/'sdirk-eight-depth-nine-first-ratios-algebraically-dependent/direct.py')).load_module()
def rawQ(g,u,v):
 def local(s,rev):
  b=1+2*s-s*s;k=4*s-b*(2-s);tau=k*(1+4*s-4*s*s)+4*s*s*(3*s-2);scale=k*b*tau
  nodes=[g*(1+j*s)for j in range(3)]
  if rev:nodes=[1-x for x in nodes]
  l=lambda x:70*x**4-140*x**3+90*x*x-20*x+1
  def interp(vals):
   cs=[[nodes[(i+1)%3]*nodes[(i+2)%3],-nodes[(i+1)%3]-nodes[(i+2)%3],1]for i in range(3)]
   return [sum(((1,-2,1)[i]*cs[i][j]*vals[i]for i in range(3)),0)for j in range(3)]
  return interp([l(nodes[0])*scale,l(nodes[1])*k*tau,l(nodes[2])*k*k*b]),interp([scale,scale*b,tau**2*b]),2*scale*(g*s)**2
 a,b,k=local(u,False);x,y,h=local(v,True);D=lambda a,b,c:old.det(list(zip(a,b,c)))
 # Columns [x,-a,b,-y], explicit four triple products.
 co0=D(a,b,y);co1=D(x,b,y);co2=D(x,a,y);co3=D(x,a,b)
 return h*h*co0*co3-k*k*co1*co2
def redQ(g,u,v):
 gate=lambda s:s**8*(1+2*s-s*s)**6*(4*s-(1+2*s-s*s)*(2-s))**2*(4*s**3-12*s**2+3*s+2)**2
 x,r=divmod(rawQ(g,u,v),1024*g**6*(u-v)*gate(u)*gate(v));assert r.is_zero();return x
def literal():
 Z=ZZ.get(('u','v'));u,v=Z.gens();ds=[redQ(g,u,v).to_dict()for g in range(2,19)];q={}
 for i in range(16):
  for j in range(16):
   f=old.B.interpolate([int(x.get((i,j),0))for x in ds])
   for k,c in enumerate(f):
    if c:q[k,i,j]=int(c)
 return q
def square(K,gg,u,v,a,d):
 z=K(0);one=K(1);g=K(gg);B,C1,T=old.coefficients(gg,u,v,a,d,True);W=T[0][0];rho=T[0][1]/W
 c4=(C1[1][0]*W-T[1][0]*C1[0][0])/(B[1][0]*W-T[1][0]*B[0][0])
 beta=1+2*u-u*u;k=4*u-beta*(2-u);s=3*u-2;t=g*u;cl=[g,g+t,g+2*t,a,c4];n=[[]]
 def obj(ns,cs):
  N=lambda w:[sum((x*y for x,y in zip(q,w)),z)for q in ns];h=lambda w:[(c-g)*x for c,x in zip(cs,w)];c=lambda w:[y*x for y,x in zip(cs,w)];A=lambda w:[g*x+y for x,y in zip(w,N(w))]
  ones=[one]*len(cs);D=[x-y/2 for x,y in zip(A(cs),c(cs))];V=[2*s*((y-g-t)*w)-2*k*x for y,w,x in zip(cs,N(ones),N(N(ones)))]
  def R0(w):return [a-b-q for a,b,q in zip(c(A(w)),A(c(w)),A(A(w)))]
  return N,h,c,D,V,R0
 for j in range(1,5):
  def e(taps):
   N,h,c,D,V,R0=obj(n+[taps],cl[:j+1]);onev=[one]*(j+1)
   sys=[N(onev)[-1]-h(onev)[-1]]
   if j==2:sys.append(V[-1])
   if j>=3:sys +=[2*N(h(h(onev)))[-1]-h(N(h(onev)))[-1]-N(N(h(onev)))[-1],h(D)[-1]-beta*N(D)[-1]]
   if j==4:sys.append((c4-a)*V[-1]-rho*N(V)[-1])
   return sys
  y=e([z]*j);M=list(zip(*[[b-a for a,b in zip(y,e([one if h==i else z for i in range(j)]))]for h in range(j)]))
  det=old.det(M);assert not det.is_zero();n0=[old.det([list(r[:i])+[-y[j0]]+list(r[i+1:])for j0,r in enumerate(M)])/det for i in range(j)];assert not n0[-1].is_zero() and all(a.is_zero()for a in e(n0));n.append(n0)
 N,h,c,D,V,R0=obj(n,cl);os=[one]*5;cs=[R0(w)for w in [os,cl,c(cl),N(N(os))]];den=old.det([r[:4]for r in cs]);num=old.det(cs+[[w*w for w in D]])
 assert not den.is_zero() and not num.is_zero();return -num/den
def site(data):
 p,g=data['p'],data['g'];Z=MC.get(('u','v'),p);u,v=Z.gens();q=old.qco(g,u,v);h=g**4*u**3*(u-1)**2*(u-2)*v**3*(v-1)**2*(v-2);S,e=divmod(q[0]*q[3]-q[1]*q[2],h**3*168955354770571264);assert e.is_zero()
 C=redQ(g,u,v);du=S.resultant(C,1);dv=S.resultant(C,0);du=F([int(du.to_dict().get((i,0),0))for i in range(541)],p);dv=F([int(dv.to_dict().get((0,i),0))for i in range(541)],p)
 assert du.degree()==dv.degree()==540 and du==dv and list(map(int,du))==data['D']
 for row in data['parts']:
  mod=F(row['f'],p);assert mod.factor()[1]==[(mod,1)]
  if mod.degree()==1:K=FF(p,1);U=K(-int(mod[0])*pow(int(mod[1]),-1,p)%p)
  else:K=FF(modulus=PC(p)(row['f']),var='u');U=K.gen()
  P=FP(K);e=lambda f:P([sum((int(f.to_dict().get((i,j),0))*U**i for i in range(f.degrees()[0]+1)),K(0))for j in range(f.degrees()[1]+1)])
  # Bezout in v on this actual u component (both complete original equations); there is exactly one finite v.
  f0,f1=e(S),e(C);vlin,a0,a1=f0.xgcd(f1);assert a0*f0+a1*f1==vlin and vlin.degree()==1
  V=-vlin[0]/vlin[1];enc=lambda a:list(map(int,a.to_list()));assert enc(V)==row['v']
  q=old.qco(g,U,V);cf,cr=q[1]/q[0],q[2]/q[0];assert [enc(cf),enc(cr)]==[row['a'],row['d']]
  w=[square(K,g,U,V,cf,cr),square(K,g,V,U,cr,cf)];assert [enc(x)for x in w]==row['res'] and all(F(r,p)%mod==F(s,p) for r,s in zip(data['res'],row['res']))
 print('literal complete degree-540 projections on both axes at',p,g,'componentwise opposite gcd and two independently expanded genuine five-stage squares')
def main():
 data=json.loads((R/'controls.json').read_text());coords=literal();assert hashlib.sha256(repr(sorted(coords.items())).encode()).hexdigest()==data['sha']
 print('17 complete integer g slices with separate three-site Lagrange fits reconstruct all 4199 primitive three-variable quartic-Segre coefficients')
 for s in data['data']:site(s)
if __name__=='__main__':main()
