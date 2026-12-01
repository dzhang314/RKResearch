from heads import *
from flint import fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx
from itertools import product
from math import prod
def hor(cs,t):
 z=t*0
 for c in list(cs)[::-1]:z=z*t+c
 return z
def det(rows,mod=None):
 one=rows[0][0]**0;acc={0:one}
 for row in rows:
  temp={}
  for mask,q in acc.items():
   for j,z in enumerate(row):
    if mask>>j&1:continue
    d=mask|1<<j;v=q*z
    if mod is not None:v=v%mod
    temp[d]=temp.get(d,one*0)+(-1)**((mask>>(j+1)).bit_count())*v
  acc=temp
 z=acc[(1<<len(rows))-1];return z if mod is None else z%mod
def run(p,v,s,st):
 A,B,m,a,b,h4=par(p,v,st);rc=nmod_mpoly_ctx.get(('g','y'),p);g,y=rc.gens();O=rc.constant(1);I=lambda z:pow(z,-1,p);beta=g*s;L=lambda z:(1+z*(-20+z*(90+z*(-140+70*z))))*I(70);l1=lambda z:z-I(2);l2=lambda z:z*z-z+I(6);l3=lambda z:z**3-3*I(2)*z*z+3*I(5)*z-I(20);K=lambda z:1+12*l1(z)*l1(beta)+180*l2(z)*l2(beta)+2800*l3(z)*l3(beta)
 la,lb,ka,kb=L(g*A),L(g*B),K(g*A),K(g*B);cl=a*kb-b*ka;ck=b*la-a*lb;D=la*kb-lb*ka;C=lambda z:cl*L(z)+ck*K(z)
 # Physical taps via explicit functional evaluation at A,B,s rather than a residual d.
 def moments(Y,h,d,tags):
  rs=[d*(Y-1)-2*h,d*(Y*Y*I(2)-Y)-2*h,d*(Y**3*I(3)-Y*Y)-4*I(3)*h];w=[]
  for i,t in enumerate(tags):
   oth=[z for j,z in enumerate(tags) if j!=i];cf=nmod_poly([1],p);zz=nmod_poly([0,1],p)
   for z in oth:cf*=zz-z
   w.append(sum(int(z)*b0 for z,b0 in zip(cf.coeffs(),rs))*I(prod((t-z for z in oth))))
  return d*(Y**3-Y**4*I(4))+2*h+sum(x*z**3 for x,z in zip(w,tags)),h+sum(x*z for x,z in zip(w,(a,b,0)))
 t4,hA= moments(s,0,1,[A,B]);t5,hB=moments(y,C(g*y),D,[A,B,s]);td=[A**3-A**4*I(4)+2*a,B**3-B**4*I(4)+2*b+m*A**3,t4,t5];ad=[a,b+m*a,hA,hB]
 base=[[a*O,A*a*O,la],[b*O,B*b*O,lb],[0*O,0*O,L(beta)],[C(g*y),y*C(g*y),D*L(g*y)]];pair=[]
 for last in (td,ad):
  E=det([row+[a0] for row,a0 in zip(base,last)]);z,rm=divmod(E,(y-A)*(y-B));assert not rm;pair.append(z)
 raw=pair[0].resultant(pair[1],1);uni=lambda z:nmod_poly([int(z.to_dict().get((i,0),0)) for i in range(z.degrees()[0]+1)],p);rem=uni(raw)
 for gd in (g,D,cl,L(beta),C(beta)):
  f=uni(gd)
  while (gg:=rem.gcd(f)).degree()>0:rem=rem//gg
 assert rem.degree()==30 and rem.gcd(rem.derivative()).degree()==0
 counts=[0,0]
 for fg,ng in rem.factor()[1]:
  e=fg.degree();F=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)(list(map(int,fg.coeffs()))));R=fq_default_poly_ctx(F);h=F.gen() if e>1 else F(-int(fg[0]));z=R.gen();cv=lambda f:sum((int(zz)*h**i*z**j for (i,j),zz in f.to_dict().items()),z*0);pa,pb=map(cv,pair);yy=pa.gcd(pb);assert yy.degree()==1;Y=-yy[0]/yy[1];be=h*s;x=1-h;cp=cv(C(y));l=R([1,-20,90,-140,70])/70;cu=x-h*z;k=1+2*z-z*z;H=-2+z+4*z*z-z**3;J=2+3*z-12*z*z+4*z**3
  for rear in (True,False):
   d=x-h*(2-z if rear else 2*z);cn=hor(cp.coeffs(),cu);dn=hor(cp.coeffs(),d)
   if rear:
    # Direct star collinearity, then remove only its three physically impossible u=0,1,2 factors.
    raw=(2-z)*cn-z*dn+2*(z-1)*k*cp(x);qu,rm=divmod(raw,z*(z-1)*(z-2));assert rm.is_zero() and qu.degree()==2
   else:
    raw=H*dn+2*J*cn-k*J*cp(x);qu,rm=divmod(raw,z*z);assert rm.is_zero() and qu.degree()==5
   vals=[h*A,h*B,h*Y,x,cu,d];rows=[];rden=k*(x-cu)
   for i,t in enumerate(vals):
    tt=R([t]) if i<4 else t
    if i<3:wt=rden*cp(t);rhs=(k*(t-cu)*cp(x)+(x-t)*cn)*(t-be)*l(t)
    else:
     wt=R.one() if i==3 else (k if i==4 or rear else -k*J)
     rhs=(tt-be)*hor(l.coeffs(),tt)*(H if i==5 and not rear else 1)
    rows.append([(wt*tt**j)%qu for j in range(5)]+[rhs%qu])
   out=det(rows,qu);assert qu.gcd(out)==1,(p,v,s,st,rear,e,qu.gcd(out).degree());counts[0 if rear else 1]+=e*qu.degree()
 assert counts==[60,150];print('independent raw four-row minors, direct gap and six-row evaluation determinant',p,v,st,s,counts,flush=True)
if __name__=='__main__':
 import sys
 for p in list(map(int,sys.argv[1:])) or (3121,4919):
  for v0,_ in nmod_poly([-1,0,2],p).roots():
   v=int(v0)
   for st in (True,False):
    rr=par(p,v,st)[-1].roots();assert len(rr)==3
    for s,_ in rr:run(p,v,int(s),st)
