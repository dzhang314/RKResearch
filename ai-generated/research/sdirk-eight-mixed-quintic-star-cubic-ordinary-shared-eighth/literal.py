"""Rebuild the symmetric input coefficients from four actual cubic-head interpolation samples and holdouts."""
from flint import nmod_poly,nmod_mpoly_ctx
from hashlib import sha256

def digest(z):return sha256(repr(sorted((k,int(a)) for k,a in z.to_dict().items())).encode()).hexdigest()
def interp(xs,ys,p):
 X=nmod_poly([0,1],p);Q=X*0;N=Q+1
 for x,y in zip(xs,ys):Q+=N*((int(y)-int(Q(x)))*pow(int(N(x)),-1,p)%p);N*=X-x
 return Q

def make(p,v,u,t):
 P=lambda a:nmod_poly(a,p);X=P([0,1]);U=t+1;iv=lambda q:pow(int(q)%p,-1,p);A=2+2*v;B=2-2*v;hs=P([6,-18,9,-1])*iv(8);a=A%p;b=B%p;k=(1+2*u-u*u)%p;c=(t-u)%p;L=P([pow(U,4,p)*iv(70),-2*U**3*iv(7),9*U*U*iv(7),-2*U,1]);C=P([-U**3*iv(20),3*U*U*iv(5),-3*U*iv(2),1]);E=(X-a)*(X-b);l0=interp((a,b),(int(L(a))*iv(hs(a)),int(L(b))*iv(hs(b))),p);D,rr=divmod(L-l0*hs,E);assert rr.is_zero();d1=int(D[1]);d2=int(D[2]);
 if not d2:return
 pairs=[]
 for s in range(30):
  y=(-s-d1*iv(d2))%p;e=s*y%p
  if s==y or s in (a,b) or y in (a,b) or not hs(s) or not hs(y) or any(q[0]==e for q in pairs):continue
  assert D(s)==D(y);pairs.append((e,s,y))
  if len(pairs)==7:break
 assert len(pairs)==7;levels=[[],[],[],[]];dg=[(3,0),(6,2),(7,5),(7,5)];RR=list(range(9))
 for r in RR:
  q,rr=divmod(int(L(r))*C-int(C(r))*L,X-r);assert rr.is_zero();l1=interp((a,b),(int(q(a))*iv(hs(a)),int(q(b))*iv(hs(b))),p);W,rr=divmod(q-l1*hs,E);assert rr.is_zero();vals=[]
  for P0,s,y in pairs:
   ws,wy=int(W(s)),int(W(y));F=d2*(ws-wy)*iv(s-y)%p;h=int(D(s));j=(s*wy-y*ws)*iv(s-y)%p;Su=h*q-j*L;Tv=h*l1-j*l0;nodes=(a,b,s,y);st=interp(nodes,[(e-r)*int(Tv(e))*int(L(e))*iv(hs(e)) for e in nodes],p);G0=(2*int(Su(c))*int(Tv(t))-k*int(Su(t))*int(Tv(c)))%p
   N=lambda e:pow(d2,3,p)*int(hs(s))*int(hs(y))*((e-r)*int(Tv(e))**2*int(L(e))-int(st(e))*int(Su(e)))%p
   vals.append([F,G0,N(t),N(c)])
  ps=[q[0] for q in pairs]
  for i,(dr,dp) in enumerate(dg):
   pp=interp(ps[:dp+1],[V[i] for V in vals[:dp+1]],p);assert all(int(pp(x))==w[i] for x,w in zip(ps,vals));levels[i].append(pp)
 out=[]
 for i,(dr,dp) in enumerate(dg):
  ts={}
  for j in range(dp+1):
   f=interp(RR[:dr+1],[w[j] for w in levels[i][:dr+1]],p);assert all(int(f(r))==int(w[j]) for r,w in zip(RR,levels[i]));ts.update({(k,j):int(y) for k,y in enumerate(f.coeffs())})
  out.append(ts)
 return out

def full(p,v,u):
 ds=[];ts=[];dgs=[(9,3,0),(20,6,2),(38,7,5),(38,7,5)];C=nmod_mpoly_ctx.get(('t','r','p'),p)
 for t in range(60):
  z=make(p,v,u,t)
  if z is not None:ds.append(z);ts.append(t)
  if len(ds)==40:break
 assert len(ds)==40;parents=[]
 for i,(dt,dr,dp) in enumerate(dgs):
  cf={}
  for r in range(dr+1):
   for j in range(dp+1):
    f=interp(ts[:dt+1],[z[i].get((r,j),0) for z in ds[:dt+1]],p);assert all(int(f(t))==z[i].get((r,j),0) for t,z in zip(ts,ds));cf.update({(k,r,j):int(h) for k,h in enumerate(f.coeffs())})
  parents.append(C.from_dict(cf))
 print('four independently rebuilt symmetric parents: 40 heights, nine marked clocks, seven actual split head products with holdouts',[(z.degrees(),digest(z)) for z in parents],flush=True);return parents
