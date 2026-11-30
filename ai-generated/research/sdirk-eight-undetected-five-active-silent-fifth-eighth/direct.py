"""Independent monic Legendre quadrature and literal fifth and sixth augmented moment ranks."""
from pathlib import Path
import sys,itertools
from flint import fq_default_ctx,fq_default_poly_ctx
sys.path.append(str(Path(__file__).resolve().parent.parent/'sdirk-eight-silent-one-eight-reverse-live-quadratic-T-zero-l3-silent8-closed'))
from zero_local import extend,factors
def prod(o,args):
 for a in args:o*=a
 return o
def cast(P,f,ip):return P([ip(z) for z in f.coeffs()])
def det(K,M):
 D=K(1);M=[v[:] for v in M]
 for i in range(len(M)):
  j=next((j for j in range(i,len(M)) if not M[j][i].is_zero()),None)
  if j is None:return K(0)
  if i!=j:D=-D;M[i],M[j]=M[j],M[i]
  b=M[i][i];D*=b
  for j in range(i+1,len(M)):
   v=M[j][i]/b;M[j]=[s-v*t for s,t in zip(M[j],M[i])]
 return D
def ips(X,xs,ys):
 f=0*X;E=f+1
 for x,y in zip(xs,ys):f+=E*(y-f(x))/E(x);E*=X-x
 return f
def leg(z):
 c=z**3-3*z*z/2+3*z/5-(1+0*z)/20
 l=(z-(1+0*z)/2)*c-9*((z-(1+0*z)/2)**2-(1+0*z)/12)/140
 v=(z-(1+0*z)/2)*l-4*c/63
 return l,c,v
def ord3(z,h):return [z-1-2*h,z*z/2-z-2*h,z**3/3-z*z-4*h/3]
def literal(U,X,e,hs,x,h):
 ms=ord3(x,h);w=[]
 for i,ei in enumerate(e):
  q=prod(0*X+1,[(X-j)/(ei-j) for k,j in enumerate(e) if k!=i]);w.append(sum((q[j]*ms[j] for j in range(len(e))),U(0)))
 assert all(sum((v*k**j for v,k in zip(w,e)),U(0))==ms[j] for j in range(len(e)))
 return h+sum((wi*hh for wi,hh in zip(w,hs)),U(0)),2*h+x**3-x**4/4+sum((wi*zi**3 for wi,zi in zip(w,e)),U(0))
def run(p,v,u,fr):
 K=fq_default_ctx(p,1);P=fq_default_poly_ctx(K);X=P.gen();A=K(2+2*v);B=K(2-2*v if fr=='star' else 3+4*v);m=K(0) if fr=='star' else K(1+6*v)/2;ha=(A-1)/2;hb=(B-1-m)/2
 def Hs(z):
  a,b,c=ord3(z,K(0));return c-(A+B)*b+A*B*a
 H=Hs(X);assert H.degree()==3;n=0
 for f,me in factors(H):
  U,V,ip,s=extend(K,P,f);g=V.gen();a,b,m1,h1,h2=map(ip,(A,B,m,ha,hb));x=1-g;q=g*s;c=x-u*g;Z=[leg(i) for i in (q,c,x)];H=V.zero()
  for per in itertools.permutations(range(3)):H+=(-1)**sum(per[i]>per[j] for i,j in [(0,1),(0,2),(1,2)])*prod(V.one(),[Z[i][k] for i,k in enumerate(per)])
  H,rr=divmod(H,(q-c)*(q-x)*(c-x));assert rr.is_zero() and H.degree()==9
  for j,ej in factors(H):
   F,W,jp,G=extend(U,V,j);xx=W.gen();a1,b1,hA,hB,m2,ss=map(jp,(a,b,h1,h2,m1,s));x=1-G;c=x-u*G;q=G*ss;pe=[q,c,x];Z=[leg(i) for i in pe];co=[]
   for i,k in [(0,1),(0,2),(1,2)]:
    l,cc,p5=Z[i];l1,c1,p51=Z[k];D=l*c1-cc*l1
    if not D.is_zero():co=[(cc*p51-c1*p5)/D,(l1*p5-l*p51)/D];break
   assert len(co)==2;l,cc,p5=leg(xx);den=prod(W.one(),[xx-v for v in pe]);n2,rr=divmod(p5+co[0]*l+co[1]*cc,den);assert rr.is_zero() and n2.degree()==2
   nd=[a1,b1,ss];hh=[hA,hB,F(0)];l4=lambda x:leg(G*x)[0];la=ips(xx,nd[:2],[l4(a1)/hA,l4(b1)/hB]);CA=(hA,hB+m2*hA);CT=(a1**3-a1**4/4+2*hA,b1**3-b1**4/4+2*hB+m2*a1**3)
   laa=ips(xx,nd[:2],[CA[i]/hh[i] for i in range(2)]);ltt=ips(xx,nd[:2],[CT[i]/hh[i] for i in range(2)]);AA,TT=literal(F,xx,nd[:2],hh[:2],ss,F(0));sa=AA/l4(ss);st=TT/l4(ss)
   def row(x,h):
    a,t=literal(F,xx,nd,hh,x,h);return (a-laa(x)*h-sa*(l4(x)-la(x)*h),t-ltt(x)*h-st*(l4(x)-la(x)*h))
   def read(U,rr,x):
    f=rr(x,U(0));g=rr(x,U(1));return f,[a-b for a,b in zip(g,f)]
   for j1,px in enumerate(nd):
    ff,slope=read(F,row,px);assert any(not z.is_zero() for z in slope) and all((ff[k]+slope[k]*hh[j1]).is_zero() for k in (0,1))
   E=prod(W.one(),[xx-i for i in nd]);pts=[]
   for k in range(15):
    x=F(k)
    if E(x).is_zero():continue
    ff,sl=read(F,row,x);pts.append((x,(ff[0]*sl[1]-ff[1]*sl[0])/E(x)))
    if len(pts)==7:break
   J=ips(xx,[x for x,y in pts[:3]],[y for x,y in pts[:3]]);assert J.degree()==2 and all(J(i)==j for i,j in pts[3:])
   # Interpolate one original slope/ordinate directly at eight fifth trial clocks, with two holdouts.
   tr=[F(j) for j in range(8)];IJ=[ips(xx,tr[:6],[read(F,row,x)[c][i] for x in tr[:6]]) for c in (0,1) for i in (0,1)]
   for x in tr[6:]:
    ff,sl=read(F,row,x);assert [f(x) for f in IJ]==list(ff)+sl
   for k,ek in factors(J):
    R,S,sp,y=extend(F,W,k);N=cast(S,n2,sp);v0,v1,e0,e1=[cast(S,z,sp)(y) for z in IJ];assert not(e0.is_zero() and e1.is_zero());h5=-v0/e0 if not e0.is_zero() else -v1/e1;assert v0+e0*h5==v1+e1*h5==R(0)
    for l,el in factors(N):
     T,B1,up,z=extend(R,S,l);emb=lambda x:up(sp(x));G0=emb(G);s0=z/G0;nodes=list(map(emb,nd))+[up(y)];H4=list(map(emb,hh))+[up(h5)];ms=ord3(s0,T(0));L=leg(z)[0]
     M=[[v**i for v in nodes]+[ms[i]] for i in range(3)]+[H4+[emb(sa)*L],[v**3 for v in nodes]+[s0**4/4-s0**3+emb(st)*L]]
     assert not det(T,M).is_zero();n+=f.degree()*j.degree()*k.degree()*l.degree()
 assert n==108;print('independent five-active true monic orthogonal quintic + direct actual 5x5 sixth augmented minors',fr,p,v,u,n,flush=True)
if __name__=='__main__':
 for p,v,u in ((1783,79,191),(65521,181,34073)):
  for f in ('star','arithmetic'):
   for a in (v,p-v):run(p,a,u,f)
