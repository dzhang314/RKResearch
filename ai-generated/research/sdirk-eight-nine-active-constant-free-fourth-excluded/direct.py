"""Independent slope-first literal fifth, followed by three-tail interpolation for each individual gap."""
from flint import nmod_mpoly_ctx,nmod_poly,fq_default_ctx,fq_default_poly_ctx,fmpz_mod_poly_ctx
from itertools import product
from math import prod
from collections import Counter
def hor(q,z):
 x=0*z
 for a in list(q)[::-1]:x=x*z+a
 return x
def det(a):
 if len(a)==1:return a[0][0]
 return sum(((-1)**j*x*det([r[:j]+r[j+1:] for r in a[1:]]) for j,x in enumerate(a[0])),a[0][0]*0)
def extension(p,K,Q,P,state):
 for f,n in P.factor()[1]:
  e=f.degree()
  if e==1:yield K,Q,-f[0]/f[1],state,1;continue
  K1=fq_default_ctx(p,int(K.degree())*e,var='z');Q1=fq_default_poly_ctx(K1);c0=Q1(list(map(int,K.modulus().coeffs()))).roots()[-1][0];cv=lambda w:hor(list(map(int,w.to_list())),c0);us=Q1([cv(w) for w in f.coeffs()]).roots();assert len(us)==e;yield K1,Q1,us[-1][0],list(map(cv,state)),e
def check(p,w,fr,g,s):
 K=nmod_mpoly_ctx.get(('y','z'),p);y,z=K.gens();iv=lambda n:pow(int(n)%p,-1,p);A=(2+2*w)%p;B=(2-2*w if fr else 3+4*w)%p;m=0 if fr else (1+6*w)*iv(2)%p;ha=(A-1)*iv(2)%p;hb=(B-1-m)*iv(2)%p;ll=[1,-20,90,-140,70];mm=[-1,12,-30,20];L=lambda Y:hor(ll,g*Y);M=lambda Y:hor(mm,g*Y);la,lb,ma,mb=[f(t)%p for f,t in ((L,A),(L,B),(M,A),(M,B))];H4=-(s**3*iv(3)-s**2-(A+B)*(s*s*iv(2)-s)+A*B*(s-1))*iv(-4*iv(3)+2*(A+B)-2*A*B)%p;ht=lambda V:(ha*lb-hb*la+(B-A)*la*lb*V)*iv(ma*lb-mb*la);hh=lambda V:((hb-B*lb*V)*ma-(ha-A*la*V)*mb)*iv(ma*lb-mb*la);h=lambda Y:ht(z)*M(Y)+(hh(z)+Y*z)*L(Y)
 assert h(A)==K.constant(ha) and h(B)==K.constant(hb) and h(s)==K.constant(H4)
 def work(Y,h,sites,defs):
  P=[Y-1-2*h,Y*Y*iv(2)-Y-2*h,Y**3*iv(3)-Y*Y-4*iv(3)*h];taps=[]
  if len(sites)==2:taps=[(B*P[0]-P[1])*iv(B-A)];taps.append(P[0]-taps[0])
  else:
   for j,x in enumerate(sites):
    a,b=[v for i,v in enumerate(sites) if i!=j];taps.append((P[2]-(a+b)*P[1]+a*b*P[0])*iv((x-a)*(x-b)))
  return [h,Y*h,L(Y),Y**3-Y**4*iv(4)+2*h+sum((a*b**3 for a,b in zip(taps,sites)),0*Y),h+sum((a*b for a,b in zip(taps,defs)),0*Y)]
 R=[[ha,A*ha,la,A**3-A**4*iv(4)+2*ha,ha],[hb,B*hb,lb,B**3-B**4*iv(4)+2*hb+m*A**3,hb+m*ha],work(s,H4,[A,B],[ha,hb]),work(y,h(y),[A,B,s],[ha,hb,H4])];f=[]
 for j in (3,4):
  rr=det([[r[n] for n in (0,1,2,j)] for r in R]);q,b=divmod(rr,(y-A)*(y-B)*(y-s));assert not b;f.append(q)
 U=f[0].resultant(f[1],0);U,rem=divmod(U,z*z);assert not rem and U.degrees()==(0,2);dd=U.to_dict();Q=nmod_poly([int(dd.get((0,j),0)) for j in range(3)],p);counts=Counter()
 for ft,n in Q.factor()[1]:
  de=ft.degree();assert n==1;K0=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)(list(map(int,ft.coeffs()))));U0=fq_default_poly_ctx(K0);beta=K0.gen() if de!=1 else K0(-int(ft[0]));ym=U0.gen();pf=[]
  for fk in f:
   dd=fk.to_dict();pf.append(U0([sum((int(dd.get((i,j),0))*beta**j for j in range(2)),K0(0)) for i in range(4)]))
  assert pf[0].gcd(pf[1]).degree()==1;ck,cl=ht(beta),hh(beta);gg=K0(g);ak,bk,sk,ba,bc,bh=map(K0,[A,B,s,ha,hb,H4]);hb1=lambda Y:ck*hor(mm,gg*Y)+(cl+Y*beta)*hor(ll,gg*Y);u=U0.gen();x=1-gg;c=x-gg*u;k=1+2*u-u*u;H=-2+u+4*u*u-u**3;J=2+3*u-12*u*u+4*u**3
  for re in (True,False):
   x=1-gg;c=x-gg*u;k=1+2*u-u*u;H=-2+u+4*u*u-u**3;J=2+3*u-12*u*u+4*u**3;d=x-gg*(2-u if re else 2*u);xx,cc,dd=map(lambda t:hb1(t/gg),(x,c,d));T=((2-u)*cc-u*dd+2*(u-1)*k*xx if re else H*dd+2*J*cc-k*J*xx);T,b=divmod(T,(u*(u-1)*(u-2) if re else u*u));assert b.is_zero() and T.degree()==(2 if re else 6)
   for K1,P,t,vs,du in extension(p,K0,U0,T,[gg,ak,bk,sk,ba,bc,bh,ck,cl,beta]):
    g1,a,b,s1,a0,b0,s0,p0,p1,bt=vs;x=1-g1;c=x-g1*t;d=x-g1*(2-t if re else 2*t);k=1+2*t-t*t;H=-2+t+4*t*t-t**3;J=2+3*t-12*t*t+4*t**3;r8=k if re else -k*J;n8=K1(1) if re else H;nodes=[x,c,d];assert all(t!=a for j,t in enumerate(nodes) for a in nodes[:j]) and all(not w.is_zero() for w in (k,r8,n8));hfn=lambda X:p0*hor(mm,X)+(p1+X/g1*bt)*hor(ll,X);lg=lambda X:hor(ll,X);v=[lg(x),lg(c)/k,n8*lg(d)/r8];hc=hfn(c)/k;hd=n8*hfn(d)/r8;rho=lambda X:((d-X)*hc+(X-c)*hd)/(d-c);assert rho(x)==hfn(x)
    fac=lambda Y:prod(Y-z for z in nodes);vb=lambda Y:sum((w*prod((Y-z)/(t-z) for i,z in enumerate(nodes) if i!=j) for j,(t,w) in enumerate(zip(nodes,v))),K1(0));rows=[]
    for Y,h0 in zip([g1*a,g1*b,g1*s1],[a0,b0,s0]):
     fg=h0*fac(Y);rows.append([fg,h0*vb(Y)-lg(Y)*rho(Y),Y*fg])
    assert not det(rows).is_zero();counts[re]+=de*du
 assert counts==Counter({True:4,False:12});print('independent slope / all gap fibers / interpolated quartic contradicted',p,w,fr,g,s,Q.degree(),sorted(counts.items()),flush=True)
if __name__=='__main__':
 for p,vs,points in ((20113,(9459,10654),(((14279,15536),(2539,11685)),((14279,15536),(1695,14402)))),(20129,(2443,17686),(((15176,4262),(2797,5125)),((9128,19177),(10910,17786))))):
  for v,pts in zip(vs,points):
   assert 2*v*v%p==1
   for fr,(g,s) in zip((True,False),pts):check(p,v,fr,g,s)
