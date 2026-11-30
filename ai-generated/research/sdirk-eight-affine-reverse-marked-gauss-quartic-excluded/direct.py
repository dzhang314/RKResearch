"""Independent: fit the *actual unmarked* fifth directly and solve for the two missing nodes at 3 Gauss nodes."""
from flint import nmod_poly,fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx
from itertools import product
from math import prod
from collections import Counter
def hor(cs,t):
 z=t*0
 for c in list(cs)[::-1]:z=z*t+c
 return z
def det(M):
 if len(M)==1:return M[0][0]
 return sum(((-1)**j*z*det([r[:j]+r[j+1:] for r in M[1:]]) for j,z in enumerate(M[0])),M[0][0]*0)
def solve(M,r):return [det([[r[j] if k==i else x for k,x in enumerate(row)] for j,row in enumerate(M)])/det(M) for i in range(len(M))]
def run(p,v,beta,head,gg0):
 A=(2+2*v)%p;B=(2-2*v if head else 3+4*v)%p;m=(0 if head else (1+6*v)*pow(2,-1,p))%p;a=(A-1)*pow(2,-1,p)%p;b=(B-1-m)*pow(2,-1,p)%p
 X=nmod_poly([0,1],p);pi=prod((X-r for r in gg0 if r!=beta),start=X*0+1);diag=(b*hor(pi.coeffs(),A*X)-a*hor(pi.coeffs(),B*X));assert diag.degree()==3;rows=Counter()
 for f,n in diag.factor()[1]:
  sz=f.degree();F=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)(list(map(int,f.coeffs()))));U=fq_default_poly_ctx(F);g=F.gen() if sz>1 else F(-int(f[0]));Y=U.gen();O=F(1);zz=F(0);aa,bb,ha,hb,m0=map(F,(A,B,a,b,m));kn=lambda y:hor(list(map(int,pi.coeffs())),g*y);scale=kn(aa)/ha;h=lambda z:kn(z)/scale
  M=[[O,O,O],[O,aa,bb],[2*O/3,aa**2,bb**2]];first,sa,sb=solve(M,[Y-1,Y**2/2-Y,Y**3/3-Y**2]);y0=F(beta)/g;assert not first(y0).is_zero()
  v4,r=divmod(first/2-h(Y),(Y-aa)*(Y-bb));assert r.is_zero() and v4.degree()==1;s=-v4[0]/v4[1];hs=h(s)
  def line(y,H,sites,co,amp):
   return [H,y*H,y**3-y**4/4+2*H+sum((k*t**3 for k,t in zip(co,sites)),y*0),H+sum((k*t for k,t in zip(co,amp)),y*0)]
  L0=[line(aa,ha,[],[],[]),line(bb,hb,[aa],[m0],[ha]),line(s,hs,[aa,bb],[sa(s),sb(s)],[ha,hb])];sites=(aa,bb,s);M5=[[z**i for z in sites] for i in range(3)]
  def E(y,H):
   coeff=solve(M5,[y-1-2*H,y*y/2-y-2*H,y**3/3-y*y-4*H/3]);return det(L0+[line(y,H,sites,coeff,(ha,hb,hs))])
  assert not E(y0,zz).is_zero();E5,r=divmod(E(Y,h(Y)),(Y-aa)*(Y-bb)*(Y-s));assert r.is_zero() and E5.degree()==1;fy=-E5[0]/E5[1];rows['single actual regular fifth']+=sz
  x=1-g;um=(x-beta)/(2*g);assert not (2+3*um-12*um**2+4*um**3).is_zero()
  c=x-g*Y;d=x-2*g*Y;k=1+2*Y-Y**2;H=-2+Y+4*Y**2-Y**3;J=2+3*Y-12*Y**2+4*Y**3;m3=2-Y;ds=x-g*m3
  # Actual rear lines times their individual normalized ratio numerators.
  rowx=[Y*0+1,Y*0+x,h(x/g)];rowc=[k,k*c,h(c/g)]
  Tstar=det([rowx,rowc,[k,k*ds,h(ds/g)]]);T,r=divmod(Tstar,k*g*Y*(Y-1)*(Y-2));assert r.is_zero() and T.degree()==0
  T0=det([rowx,rowc,[-k*J,-k*J*d,H*h(d/g)]]);T,r=divmod(T0,k*g*Y**3);assert r.is_zero() and T.degree()==3
  for u0,nu in T.factor()[1]:
   n1=u0.degree()
   if n1==1:K=F;Q=U;lift=lambda z:z
   else:
    K=fq_default_ctx(p,sz*n1,var='w');Q=fq_default_poly_ctx(K);gam=Q(list(map(int,f.coeffs()))).roots()[-1][0];lift=lambda a:hor(list(map(int,a.to_list())),gam)
   uri=Q([lift(a) for a in u0.coeffs()]).roots();gg,r2,r3,r4,xx,y5,sca=map(lift,(g,g*aa,g*bb,g*s,x,g*fy,scale));un=K(1);tl=lambda t:hor(list(map(int,pi.coeffs())),t)/sca;L=Q([1,-20,90,-140,70]);W=Q([sum((L[j]/(j-i) for j in range(i+1,5)),K(0)) for i in range(4)])
   for u,mu in uri:
    rc=xx-gg*u;rd=xx-2*gg*u;k=1+2*u-u*u;peg=[r2,r3,r4,xx,rc,rd];rows0=[];rhs=[]
    for q in map(K,(j for j in gg0 if j!=beta)):
     fac=prod((q-w for w in peg),start=un)*W(q);rho=(q-rc)*k*tl(xx)+(xx-q)*tl(rc);rows0.append([fac,fac*q,-rho*(q-beta)]);rhs.append(-fac*q*q)
    assert not det(rows0).is_zero();d0,d1,eta=solve(rows0,rhs);assert not (y5*y5+d1*y5+d0).is_zero();rows['three-Gauss nodal pair excludes physical fifth']+=sz
 print('independent cubic marked mass, actual unmarked fifth, full missing pair',p,v,beta,head,sorted(rows.items()),flush=True)
if __name__=='__main__':
 for P in (15233,15289):
  vv=[i for i in range(P) if 2*i*i%P==1];ga=sorted(int(x) for x,n in nmod_poly([1,-20,90,-140,70],P).roots());assert len(ga)==4
  for v,beta,head in product(vv,ga,(True,False)):run(P,v,beta,head,ga)
