"""Full calibrated residual cubic tests at every surviving diagonal and every true fourth."""
from blocks import *
from flint import fq_default_ctx,fq_default_poly_ctx
from hashlib import sha256
def interp(C,vs,hs,alt=False):
 X=C.gen()
 if alt:
  p=C.zero()
  for j,x in enumerate(vs):
   coef=hs[j];pad=C.one()
   for k,z in enumerate(vs):
    if k!=j:pad*=X-z;coef/=x-z
   p+=pad*coef
  return p
 p=C.zero();pad=C.one()
 for z,h in zip(vs,hs):p+=pad*((h-p(z))/pad(z));pad*=X-z
 return p
def terminal(C,K,t,s,y,V,p,alt):
 X=C.gen();one=K.one();zero=K.zero();a=K(2+V);b=K(2-V)
 ha=(a-1)/2;hb=(b-1)/2
 hs=(a*b-(a+b+a*b)*s+(1+(a+b)/2)*s*s-s**3/3)/(-4*one/3+2*(a+b)-2*a*b)
 S=lambda z:z**3-3*(t+1)*z*z/2+3*(t+1)**2*z/5-(t+1)**3/20
 L=lambda z:z**4-2*(t+1)*z**3+9*(t+1)**2*z*z/7-2*(t+1)**3*z/7+(t+1)**4/70
 v=[a,b,s,t,y]
 assert t!=-one and hs!=zero and all(v[j]!=v[k] for j in range(5) for k in range(j)) and all(S(z)!=zero for z in v)
 TT=interp(C,[a,b,s],[S(a)/ha,S(b)/hb,S(s)/hs],alt);assert TT.degree()==2
 assert TT(t)!=zero and TT(y)!=zero
 h0=TT*TT*L(X);r3=interp(C,[a,b,s,t],[-h0(z)/S(z) for z in (a,b,s,t)],alt);U=h0+S(X)*r3
 for z in v:U,r=divmod(U,X-z);assert not r
 assert U.degree()==3
 u=t-X;k=1+2*u-u*u;sel=1
 for mode,d in [('star',t-(2-u)),('arithmetic',t-2*u)]:
  a0=U(d);F=((2-u)*S(X)*TT(d)*TT(t)-u*S(d)*TT(X)*TT(t)+(2*u-2)*k*S(t)*TT(X)*TT(d) if mode=='star' else (-2+u+4*u*u-u**3)*S(d)*TT(X)*TT(t)+(2+3*u-12*u*u+4*u**3)*(2*S(X)*TT(d)*TT(t)-k*S(t)*TT(X)*TT(d)))
  if alt:assert U.gcd(a0).gcd(F).degree()==0;continue
  for k0 in range(4):
   z=a0+k0*F;col=[((X**j*z)%U) for j in range(3)]
   det=sum((col[0][j]*(col[1][(j+1)%3]*col[2][(j+2)%3]-col[1][(j+2)%3]*col[2][(j+1)%3]) for j in range(3)),zero)
   if det!=zero:sel=sel*int(det.norm())%p;break
  else:raise ArithmeticError('no third-order unit combination')
 return sel
def reddata(f,p,V):return {k:int(a) for k,a in mod(f,p,V).to_dict().items()}
def reduceN(n,p):
 nn=nmod_poly([int(a.p)*pow(int(a.q),-1,p)%p for a in n.coeffs()],p)
 assert nn.degree()==n.degree() and int(nn.leading_coefficient())==1 and nn.gcd(nn.derivative())==1
 return nn
def fibers(mode,p,V,ff,uu,top,bot,nn,alt=False):
 deg=(1 if mode=='gap' else 2);crt=nmod_poly([],p);nfac=cnt=weighted=0
 for fac,e in nn.factor()[1]:
  n=fac.degree();K=fq_default_ctx(p,n*deg,'z');C=fq_default_poly_ctx(K);X=C.gen();zero=K.zero()
  ts=C([K(int(a)) for a in fac.coeffs()]).roots();assert len(ts)==n;t=ts[0][0]
  def ee(f,s):
   return sum((a*s**j*t**k for (i,j,k),a in f.items()),zero)
  a,b=ee(ff,X),ee(uu,X)
  assert a.degree()==(7 if mode=='gap' else 4) and b.degree()==8
  gg=a.gcd(b);ss=gg.roots();assert gg.degree()==deg and len(ss)==deg
  sel=1
  for s,_ in ss:
   d=ee(bot,s);assert d!=zero;y=ee(top,s)/d
   sel=sel*terminal(C,K,t,s,y,V,p,alt)%p;cnt+=1;weighted+=n
  assert sel;nfac+=1;block=nn//fac;dd,ib,_=(block%fac).xgcd(fac);assert dd==1
  crt=(crt+sel*block*ib)%nn
 if not alt:
  h,uf,vf=nn.xgcd(crt);assert h==1 and uf*nn+vf*crt==1
  seq=[[int(z) for z in h.coeffs()] for h in (nn,crt,uf,vf)];dig=sha256((';'.join(','.join(map(str,z)) for z in seq)).encode()).hexdigest()
  print('complete star six/seven terminal norms',mode,p,'degrees/leads',[(len(z)-1,z[-1] if z else 0) for z in seq],'digest',dig,flush=True)
  if p==1129:
   import ast
   raw=(Path(__file__).resolve().parents[2]/'lean/RKCert/ReviewedNative/SDIRK8PureCubicStarSixSeven.lean').read_text()
   vv=next(z.split(' := ')[1] for z in raw.splitlines() if z.startswith('private def '+mode+' : List (List Nat) := '))
   assert ast.literal_eval(vv)[:4]==seq
 print('complete star six/seven heads',mode,p,'base factors',nfac,'fourth representatives',cnt,'weighted',weighted,flush=True)
def go(mode,p,V):
 f,u,top,bot=branches(mode);nn=cuts(mode)
 from sympy import Poly,Symbol
 real=sum(j for _,j in Poly.from_list(list(map(int,reversed(nn.numer().coeffs()))),Symbol('t')).intervals())
 assert real==(37 if mode=='gap' else 20)
 print('retained irreducible diagonal degree and certified real-root count',mode,nn.degree(),real,flush=True)
 fibers(mode,p,V,*[reddata(z,p,V) for z in (f,u,top,bot)],reduceN(nn,p))
if __name__=='__main__':
 for p,V in ((1129,406),(3001,952)):
  for mode in ('gap','contact'):go(mode,p,V)
