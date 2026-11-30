from diagonal import *
def prepare(p,w,fr,g,s0):
 G=nmod_mpoly_ctx.get(('y','e'),p);y,e=G.gens();one=G.constant(1);z=one-1;iv=lambda x:pow(int(x)%p,-1,p);A=(2+2*w)%p;B=(2-2*w if fr else 3+4*w)%p;m=(0 if fr else (1+6*w)*iv(2))%p;ha=(A-1)*iv(2)%p;hb=(B-1-m)*iv(2)%p;lx=lambda z:sum((a*z**j for j,a in enumerate(L)),0*z);mx=lambda z:sum((a*z**j for j,a in enumerate(M)),0*z);f0a=ha*iv(lx(g*A))%p;f0b=hb*iv(lx(g*B))%p;f1a=mx(g*A)*iv(lx(g*A))%p;f1b=mx(g*B)*iv(lx(g*B))%p;b0=(f0b-f0a)*iv(B-A)%p;b1=(f1b-f1a)*iv(B-A)%p;h=lambda Y:(f0a+b0*(Y-A))*lx(g*Y)+e*(mx(g*Y)-(f1a+b1*(Y-A))*lx(g*Y));H4=lambda y:-(y**3*iv(3)-y*y-(A+B)*(y*y*iv(2)-y)+A*B*(y-1))*iv(-4*iv(3)+2*(A+B)-2*A*B)%p;hs=H4(s0);assert h(s0)==G.constant(hs) and h(A)==G.constant(ha) and h(B)==G.constant(hb);s=s0
 ta=(A**3-A**4*iv(4)+2*ha)%p;tb=(B**3-B**4*iv(4)+2*hb+m*A**3)%p;aa=ha;ab=(hb+m*ha)%p
 def read(Y,H,sites,Hs):
  m0=Y-1-2*H;m1=Y**2*iv(2)-Y-2*H;m2=Y**3*iv(3)-Y*Y-4*iv(3)*H;ls=[]
  if len(sites)==2:ls=[(B*m0-m1)*iv(B-A)];ls.append(m0-ls[0])
  else:
   for j,t in enumerate(sites):
    a,b=[z for i,z in enumerate(sites) if i!=j];ls.append((m2-(a+b)*m1+a*b*m0)*iv((t-a)*(t-b)))
  return Y**3-Y**4*iv(4)+2*H+sum(t*v**3 for t,v in zip(ls,sites)),H+sum(t*v for t,v in zip(ls,Hs))
 def rr(Y,H,Z,pa,pb):return ha*hb*(B-A)*Z-H*(hb*(B-Y)*pa+ha*(Y-A)*pb)
 sT,sA=read(s,hs,[A,B],[ha,hb]);lA=lx(g*A)%p;lB=lx(g*B)%p;sL=rr(s,hs,lx(g*s),lA,lB)%p;assert sL;return locals()
from flint import fq_default_ctx,fq_default_poly_ctx,fmpz_mod_poly_ctx
def ordinary(p,vv,fr,g,s,pr=False):
 D=prepare(p,vv,fr,g,s);gl=lambda n:D[n];G=gl('G');y,e=G.gens();one=G.constant(1);A,B,ha,hb,m,hs,ta,tb,aa,ab,sT,sA,sL,lA,lB=[gl(n) for n in ('A','B','ha','hb','m','hs','ta','tb','aa','ab','sT','sA','sL','lA','lB')]; lx,mx,rr,read,iv=map(gl,('lx','mx','rr','read','iv'));r0=[];r1=[]
 for h in (one*0,one):
  yT,yA=read(y,h,[A,B,s],[ha,hb,hs]);yL=rr(y,h,lx(g*y),lA,lB);r=[sL*rr(y,h,Y,a,b)-rr(s,hs,S,a,b)*yL for S,Y,a,b in ((sT,yT,ta,tb),(sA,yA,aa,ab))];(r0 if not h else r1).extend(r)
 coeff=[a-b for a,b in zip(r1,r0)];assert all(q.degrees()[0]<=1 for q in coeff);assert all(q.degrees()[0]<=4 for q in r0)
 W,rem=divmod(r0[0]*coeff[1]-r0[1]*coeff[0],(y-A)*(y-B)*(y-s));assert not rem and W.degrees()==(2,0)
 def pol(q):
  d=q.to_dict();return nmod_poly([int(d.get((i,0),0)) for i in range(q.degrees()[0]+1)],p)
 w0=pol(W);rs=list(map(pol,r0));cs=list(map(pol,coeff));ledger=[]
 for ft,mu in w0.factor()[1]:
  assert mu==1;z=ft.degree();K=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)(list(map(int,ft.coeffs()))));U=fq_default_poly_ctx(K);Y=K.gen() if z>1 else K(-int(ft[0]));loc=lambda q:K(list(map(int,(q%ft).coeffs())));cc=[loc(q) for q in cs];r=[loc(q) for q in rs];j=next(j for j in range(2) if not cc[j].is_zero());hy=-r[j]/cc[j];assert all(a+b*hy==0 for a,b in zip(r,cc))
  gg,ak,bk,ss,f0a,f1a,b0,b1,ii,jj,hs0=map(K,[g,A,B,s,gl('f0a'),gl('f1a'),gl('b0'),gl('b1'),ha,hb,hs]);H=lambda a,t: hor2(M,gg*a)-(f1a+b1*(a-ak))*hor2(L,gg*a) if t else (f0a+b0*(a-ak))*hor2(L,gg*a)
  def hfield(Y):return H(Y,0)+eps*H(Y,1)
  def V(y):return hor2(L,y)
  ker=H(Y,1);assert not ker.is_zero();eps=(hy-H(Y,0))/ker;sig=b0-b1*eps;assert not eps.is_zero() and not sig.is_zero() and not any(Y==q for q in (ak,bk,ss));u=U.gen();x=1-gg;k=1+2*u-u*u;H3=-2+u+4*u*u-u**3;J=2+3*u-12*u*u+4*u**3;c=x-gg*u;z0=K(0);uno=K(1)
  assert hfield(Y)==hy and hfield(ss)==hs0;witness=cc[j]*ker*eps*sig
  for re in (True,False):
   d=x-gg*(2-u if re else 2*u);R=k if re else -k*J;S=U([1]) if re else H3;hx,hc,hd=map(lambda t:hfield(t/gg),(x,c,d));tt=(2-u)*hc-u*hd+2*(u-1)*k*hx if re else H3*hd+2*J*hc-k*J*hx
   T,rem=divmod(tt,u*(u-1)*(u-2) if re else u*u);assert rem.is_zero() and T.degree()==(2 if re else 6)
   sites=[U([gg*ak]),U([gg*bk]),U([gg*ss]),U([x]),c,d];rr=[U([ii]),U([jj]),U([hs0]),U([1]),k,R];res=[]
   for second in (False,True):
    p0=d if second else c;rc=R if second else k;sc=S if second else U([1]);val=hd if second else hc;scale=rc*(x-p0);rr2=[z*scale for z in rr[:3]]+rr[3:];pp=[(w-p0)*rc*hx+(x-w)*sc*val for w in sites[:3]]+[U([1]),U([1]),S];f=U([])
    for j,w in enumerate(sites):
     js=[i for i in range(6) if i!=j];ff=(-1)**j*V(w)*pp[j]
     for i in js:ff*=rr2[i]
     for n,i in combinations(js,2):ff*=sites[i]-sites[n]
     f+=ff
    res.append(T.gcd(f));assert res[-1].degree()==0;witness*=fres(T,f)
   q=res[0].gcd(res[1]);print('singular fifth physical rear',p,vv,fr,g,s,z,re,T.degree(),[z.degree() for z in res],q.degree(),flush=True);assert q.degree()==0
   witness*=T[T.degree()]
  assert not witness.is_zero();ledger.append((ft,int(witness.norm())%p))
 assert sum(h.degree() for h,z in ledger)==2
 return w0/w0.leading_coefficient(),ledger
def hor2(q,z):
 out=0*z
 for a in q[::-1]:out=out*z+a
 return out

def fres(a,b):
 K=a.context().base_field();m,n=a.degree(),b.degree()
 if min(m,n)<0:return K(0)
 if n==0:return b[0]**m
 if m<n:return (-1)**(m*n)*fres(b,a)
 c=a%b
 return K(0) if c.is_zero() else (-1)**(m*n)*b[n]**(m-c.degree())*fres(b,c)
