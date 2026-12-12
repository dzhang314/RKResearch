from pathlib import Path
from hashlib import sha256
from contextlib import redirect_stdout
from io import StringIO
import runpy
from flint import fmpz_poly as ZZ

parent=Path(__file__).resolve().parent.parent
src=parent/'erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-affine-quotient-silent-regular-scale-exit'
mh='b1b1537e99dd41356cb419d01a10648049dd900af790b5095c3d17f12a37b28a'
rh='58f43ecd786918f202397785946a54ba40201ed1caa20376dfa3eefc3f303df0'
assert sha256((src/'SHA256SUMS').read_bytes()).hexdigest()==mh
assert sha256((src/'replay.py').read_bytes()).hexdigest()==rh
with redirect_stdout(StringIO()):
 L=runpy.run_path(str(src/'replay.py'))
GF,signature,rp,guards,G=(L[x]for x in ('GF','signature','rp','guards','G'))
def factor(tag):
 z=[f for f in GF if signature(f).startswith(tag)]
 assert len(z)==1
 return z[0]


from flint import fq_default_ctx,fq_default_poly_ctx
def modprog(p0,t0,r0,d=1,mode='regular'):
 F=fq_default_ctx(p0,d,var='a');Z=fq_default_poly_ctx(F);X=Z.gen()
 t=F(t0);r=F(r0)
 t5=t**5
 d5=lambda x:132*x**5-330*x**4+300*x**3-120*x*x+20*x-1
 if t==0 or r==0 or d5(2*t)==0:return None,'initial unit'
 A,B=d5(2*t),d5(t);rho=(16*B-5*A)/(3*A)
 a=-2112*t5/A;j=1/(264*t5*r);e=j*(20*t-F(3)/2-1/r)
 Q=X**2-e*X+j;Q2=Q(2);f=X**2*(2-X);D=-3*(X-rho);J1=a*(X-r)
 PP=-4*d5(t*X)/(3*A);m=F(1)/3+(A+4*B)*(X-2)/(3*A)
 N,rr=divmod(12*PP+X**3*(3*X**2-15*X+20),X-2)
 assert rr==0 and N-f*D==(X-1)*Q*J1
 assert Q2!=0 and N(rho)==0
 xi=(e-2)/j;gam=20-8*e+3*j
 alpha=12*rho-gam*a-12*(2+r);beta=gam*a*r+24*r
 if mode=='regular':
  if rho==r:
   return None,('regular rho=r',int((a*gam+24)))
  dd=alpha+xi*beta;nn=r*(beta+2*alpha)
  if dd==0:return None,('secant',int(nn))
  pi=nn/dd
  if pi==0:return None,'pi'
  TT=X**2-(2+xi*pi)*X+pi
  zet=(6*(2-rho)/a+(2-r)*gam/4)*j/(pi*Q2)-3/a
  assert TT(rho)!=0
 else:
  if rho in (F(0),F(2)):return None,'physical pole clock prohibited'
  if 1-xi*rho==0:return None,'pole first secant denominator'
  z=(2-rho)/(1-xi*rho)
  if rho!=r and Q(rho)==0:
   assert Q(z)==0 and z!=rho
   return None,('other Q root',int(z))
  assert z not in (rho,F(0),F(2),F(1),r) and Q(z)!=0
  pi=rho*z
  TT=(X-rho)*(X-z)
  assert TT==X**2-(2+xi*pi)*X+pi
  if rho!=r:
   assert rho==1 or Q(rho)==0
   return None,('pole at old harmonic',int(12*z*(rho-2)-a*gam*(z-r)))
  zet=(z*D(z)/J1(z)-gam/4)/(z-2)
  Zp=zet*(rho-2)+gam/4
  num=rho*(rho-1)*Q(rho)
  assert Zp!=0 and num!=0
  gp=num/Zp
  vp=f(rho)+gp
  vz=N(z)/D(z)
  wp,wz=PP(rho)-m(rho)*vp,PP(z)-m(z)*vz
  W0=lambda x,V:(-x**3*(3*x*x-15*x+20)+(14-3*x*x-3*x)*V)/12
  assert wp==W0(rho,vp) and wz==W0(z,vz)
 chi=1-3*j/(2*pi)
 lp0=2*zet-2*chi/3-3*e+3*j/2+F(14)/3
 if lp0==0:return None,'sum calibration'
 lp=Q2/lp0;l0=chi*lp
 MP=F(4)/5*(X-1)-lp*(X-2)
 M0=(4*zet/5-l0)*(X-2)+(gam+2-e)/5
 LL=M0-chi*MP
 qq,rr=divmod((3*X-7)*Q2+Q,X-2);assert rr==0
 kv=(14-3*X**2-3*X)/12+(X-1)*qq/(3*Q2)
 Br=4*lp*X**2*D/Q2-(2*X*(X-2)+12*lp*kv)*J1
 LB,rr=divmod(Br,TT);assert rr==0
 EE=4*lp*X**2/Q2+J1*MP
 B10=3*j*EE+pi*LL*LB
 DG=3*j*TT+pi*D*LL
 CP=2*X*(X-2)+12*lp*kv+D*MP
 Vg=f*DG+pi*LL*(X-1)*Q*J1
 Vp=f*CP+(X-1)*Q*EE
 old=(X-1)*Q*TT
 gr=old.gcd(DG).gcd(CP).degree()
 R0=f-4*(X-1)*Q/Q2
 R1,rr=divmod(-3*X*(3*X-7)/2+Q*(-3/Q2+(F(15)/2+3*(4-e)/Q2)/Q2*(X-2)),3*(X-2));assert rr==0
 R1*=(X-1)
 R2=(X-1)*(3*X-7+Q/Q2)/3
 L1=-3*X/2;L2=X-2
 if mode=='regular':
  c=(N*N-N*D*R0)%TT
  b1=(N*D*R1+L1*D*(PP*D-m*N))%TT
  b2=(N*D*R2+L2*D*(PP*D-m*N))%TT
 else:
  xs=(rho,z);vs=(vp,vz);ws=(wp,wz)
  c=[v*v-v*R0(x)for x,v in zip(xs,vs)]
  b1=[v*R1(x)+L1(x)*w for x,v,w in zip(xs,vs,ws)]
  b2=[v*R2(x)+L2(x)*w for x,v,w in zip(xs,vs,ws)]
 ds=b1[0]*b2[1]-b1[1]*b2[0]
 if ds==0:
  return None,('old square zero',c[0]*b1[1]-c[1]*b1[0]!=0,c[0]*b2[1]-c[1]*b2[0]!=0)
 k=(c[0]*b2[1]-c[1]*b2[0])/ds
 u=(b1[0]*c[1]-b1[1]*c[0])/ds
 R=R0+k*R1+u*R2;q=k*L1+u*L2
 def u10(I,V):
  v,rr=divmod(V*V-V*I*R-q*I*(PP*I-m*V),old)
  assert rr==0
  return v
 ug,up=u10(DG,Vg),u10(CP,Vp)
 return locals(),(B10.degree(),ug.degree(),up.degree(),B10.gcd(ug).gcd(up).degree(),gr)




def scale_data(t):
 A=132*(2*t)**5-330*(2*t)**4+300*(2*t)**3-120*(2*t)**2+20*(2*t)-1
 B=132*t**5-330*t**4+300*t**3-120*t**2+20*t-1
 return A,16*B-5*A
t=ZZ([0,1]);AA,RR=scale_data(t)
Q5=factor('3bac9a4848c6')
Q20=factor('d4356fb68470')
assert RR-3*AA==-8*Q5
HH0=2*(3*AA)**3+(3-40*t)*RR*(3*AA)**2-2*(4752*t**5-5280*t**4+1800*t**3-240*t**2+1)*RR**2*(3*AA)-528*t**5*RR**3
assert HH0.degree()==20 and divmod(HH0,Q20)[1]==0
def place(p,t,ff,rr,ro):
 FP=rp(ff,p)
 assert FP.degree()==ff.degree() and FP(t)==0 and FP.derivative()(t)!=0
 C=4752*t**5-5280*t**4+1800*t**3-240*t**2+1
 H=rp(ZZ([2,3-40*t,-2*C,-528*t**5]),p)
 assert H.degree()==3
 assert sorted((int(x),m)for x,m in H.roots())==[(r,1)for r in sorted(rr)]
 A,B=scale_data(t)
 assert t%p!=0 and A%p!=0 and (B-3*A*ro)%p==0
 return H
RR0=(2,5,5,0,0)
roots={8:25,27:28,46:55}
H5=place(67,10,Q5,roots,1)
assert H5(1)!=0
for r,c in sorted(roots.items()):
 assert modprog(67,10,r,mode='regular')[1]==RR0
 assert modprog(67,10,r,mode='pole')[1]==('pole at old harmonic',c)
print('5 3bac9a4848c6 at (67,10): rho=1; three regular and three pole chronologies fail')

roots=[7,11,12]
H20=place(29,12,Q20,roots,7)
assert H20(7)==0
for r in (11,12):
 assert modprog(29,12,r,mode='regular')[1]==RR0
 assert modprog(29,12,r,mode='pole')[1]==('other Q root',23-r)
assert modprog(29,12,7,mode='regular')[1]==('regular rho=r',24)
vals,res=modprog(29,12,7,mode='pole')
assert res==RR0
assert vals['DG'](vals['rho'])==0 and vals['CP'](vals['rho'])!=0
print('20 d4356fb68470 at (29,12): harmonic rho=7; six original chronology choices fail')
print('  pole r=7 has recovered (rho,z,g(rho),V(rho),W(rho)):',tuple(int(vals[x])for x in ('rho','z','gp','vp','wp')))
print('  its original Dg at the pole vanishes, C+ remains a unit; full quadratic and both degree-five squares have constant common gcd')
assert [factor(x).degree()for x in ('192fce8a490a','5ffca749504e')]==[23,23]
print('only the two rank-one degree-23 fields remain, total degree 46')
