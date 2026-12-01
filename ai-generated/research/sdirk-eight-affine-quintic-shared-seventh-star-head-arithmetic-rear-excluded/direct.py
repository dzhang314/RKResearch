from flint import nmod_mpoly_ctx,nmod_poly,fq_default_ctx,fq_default_poly_ctx,fmpz_mod_poly_ctx
from itertools import permutations
from math import prod
def hor(cs,t):
 w=t*0
 for h in list(cs)[::-1]:w=w*t+h
 return w
def d6(rows,mod):
 one=rows[0][0]**0;acc={0:one}
 for row in rows:
  nxt={}
  for a,h in acc.items():
   for j,t in enumerate(row):
    if a>>j&1:continue
    b=a|1<<j;nxt[b]=nxt.get(b,one*0)+(-1)**((a>>(j+1)).bit_count())*((h*t)%mod)
  acc=nxt
 return acc[63]%mod
def probe(F,P,g,r,u,A,B,cp,delta):
 X=P.gen();z=g*X;x=1-g;c=x-g*u;d=x-2*g*u;k=1+2*u-u*u;h=-2+u+4*u*u-u**3;j=2+3*u-12*u*u+4*u**3;L=lambda z:hor([1,-20,90,-140,70],z)/70;Y=X;actual=hor(cp.coeffs(),z)+delta*(Y**3-9*Y**2+18*Y-6)/8;E,rem=divmod(actual,(Y-A)*(Y-B));assert rem.is_zero() and E.degree()==2;rs=[]
 for i,t in enumerate([g*A,g*B,z,x,c,d]):
  s=P([t]) if i!=2 else t
  if i<3:wt=hor(cp.coeffs(),s)*k*(x-c);rhs=(k*(s-c)*cp(x)+(x-s)*cp(c))*(s-r)*L(s)
  else:wt=P([F(1) if i==3 else (k if i==4 else -k*j)]);rhs=(s-r)*L(s)*(h if i==5 else 1)
  rs.append([(wt*s**n)%E for n in range(5)]+[rhs%E])
 assert E.gcd(d6(rs,E))==1
def diag(p,A,aff):
 B=(4-A)%p;I=lambda z:pow(z,-1,p);a=(A-1)*I(2)%p;b=(B-1)*I(2)%p;R=nmod_mpoly_ctx.get(('q','r','g'),p);X,r,g=R.gens();o=R.constant(1);z=o-1
 def div(f,d):t,e=divmod(f,d);assert not e;return t
 def cf(f,n):return R.from_dict({(0,j,k):a for (i,j,k),a in f.to_dict().items() if i==n})
 def sub(f,q):return sum((cf(f,i)*q**i for i in range(f.degrees()[0]+1)),z)
 def stripped(f,gds):
  for t in gds:
   while True:
    nr,e=divmod(f,t)
    if e:break
    f=nr
  return f
 L=lambda q:hor([1,-20,90,-140,70],q)*I(70);l1=lambda q:q-I(2);l2=lambda q:q*q-q+I(6);l3=lambda q:q**3-3*I(2)*q*q+3*I(5)*q-I(20);K=lambda t:1+12*l1(t)*l1(r)+180*l2(t)*l2(r)+2800*l3(t)*l3(r)
 la,lb,ka,kb=L(g*A),L(g*B),K(g*A),K(g*B);cl=a*kb-b*ka;ck=b*la-a*lb;D=la*kb-lb*ka;H=cl*L(X)+ck*K(X);assert sub(H,g*A)==a*D and sub(H,g*B)==b*D
 d2=(1680*g**4-840*g**3+180*g*g-20*g+1)*I(4);d1=-1680*g**4+1050*g**3-270*g*g+35*g-2;d0=(2520*g**4-1680*g**3+540*g*g-120*g+11)*I(4);pi=1400*g**4-840*g**3+180*g*g-20*g+1
 Q=div(8*g**3*H-D*(6*g**3-18*g*g*X+9*g*X*X-X**3),(X-g*A)*(X-g*B));A0,B0,C0=[cf(Q,n) for n in range(3)];yp=(3*X-g)*I(2);Up=4*I(3)*(1-2*d0)*g**3+8*(d2-70*g**4)*yp*g*g+4*I(3)*(d2*X*X+d1*g*X+d0*g*g)*(5*g-X);Vp=d2*(X+yp)+g*d1
 if aff:Kw=Q.resultant(Up*(B0+C0*(X+yp))-8*g*g*D*Vp,0)
 else:Kw=d2*B0-g*d1*C0
 Kw=stripped(Kw,(g,pi,cl));assert Kw.degrees()==(0,15,29) if aff else Kw.degrees()==(0,3,6)
 u=X;x=1-g;c=x-g*u;d=x-2*g*u;kh=1+2*u-u*u;hh=-2+u+4*u*u-u**3;jj=2+3*u-12*u*u+4*u**3;Phi=div(hh*sub(H,d)+2*jj*sub(H,c)-kh*jj*sub(H,x),u*u)
 a0,a1,a2=3*g*g*(1-r-g),3*g*(1-r)*(1-r-2*g)*I(2),(1-r)**2*(1-r-3*g);tags=(1,1+u,1+2*u);vals=(hh,kh*hh,-kh*jj);raw=z
 for i,va in enumerate(vals):
  l,h=[t for j,t in enumerate(tags) if j!=i];raw+=[1,-2,1][i]*va*(a2-(l+h)*a1+l*h*a0)
 G=div(raw,2*u*u);Rr=stripped(G.resultant(Phi,0),(g,));assert Rr.degrees()==(0,24,34);un=lambda f:nmod_poly([int(f.to_dict().get((0,0,n),0)) for n in range(f.degrees()[2]+1)],p);dp=un(Kw.resultant(Rr,1));pi0=un(pi)
 if aff:dp=div(dp,pi0**27)
 assert dp.degree()==(1046 if aff else 237);cnt=0
 for f,m in dp.factor()[1]:
  assert m==1;deg=f.degree();F=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)(list(map(int,f.coeffs()))));P=fq_default_poly_ctx(F);ga=F.gen();U=P.gen();zr=lambda q:sum((int(c)*ga**j*U**i for (n,i,j),c in q.to_dict().items()),P.zero());rt=zr(Kw).gcd(zr(Rr));assert rt.degree()==1;be=-rt[0]/rt[1];ev=lambda q:sum((int(c)*ga**j*be**i*U**n for (n,i,j),c in q.to_dict().items()),P.zero());ut=ev(G).gcd(ev(Phi));assert ut.degree()==1;ug=-ut[0]/ut[1];probe(F,P,ga,be,ug,F(A),F(B),ev(H),ev(D)[0]);cnt+=deg
 print('direct early Legendre-kernel fit, literal reverse primitive, heterogeneous fourth determinant',p,A,aff,cnt,flush=True)
if __name__=='__main__':
 import sys
 for p in list(map(int,sys.argv[1:])) or (3121,4919):
  A=int(nmod_poly([2,-4,1],p).roots()[0][0])
  for aff in (False,True):diag(p,A,aff)
  import rankloss
  for root,m in nmod_poly([2,-4,1],p).roots():rankloss.run(p,int(root),probe)
