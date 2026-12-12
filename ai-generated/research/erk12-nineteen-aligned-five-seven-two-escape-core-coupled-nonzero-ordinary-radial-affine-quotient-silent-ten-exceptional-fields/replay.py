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
def modprog(p0,t0,r0,d=1,show=False):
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
 if Q2==0:return None,'Q at 2'
 if N(rho)==0:return None,'canceled pole'
 xi=(e-2)/j;gam=20-8*e+3*j
 alpha=12*rho-gam*a-12*(2+r);beta=gam*a*r+24*r
 dd=alpha+xi*beta;nn=r*(beta+2*alpha)
 if dd==0:return None,('secant',int(nn))
 pi=nn/dd
 if pi==0:return None,'pi'
 TT=X**2-(2+xi*pi)*X+pi
 zet=(6*(2-rho)/a+(2-r)*gam/4)*j/(pi*Q2)-3/a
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
 c=(N*N-N*D*R0)%TT
 b1=(N*D*R1+L1*D*(PP*D-m*N))%TT
 b2=(N*D*R2+L2*D*(PP*D-m*N))%TT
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



def place(tag,p,t):
 ff=factor(tag)
 ifp=rp(ff,p)
 assert ff.degree()==ifp.degree() and ifp(t)==0 and ifp.derivative()(t)!=0
 return ff

t=ZZ([0,1])
H2=2+2*(3-40*t)-8*(4752*t**5-5280*t**4+1800*t**3-240*t**2+1)-4224*t**5
fq=place('2a4b477d0aa9',13,8)
assert H2==-80*t*fq
_, rec=modprog(13,8,2)
assert rec==(2,5,5,0,0)
regular=1
exact_bad=0
total=4
closed={'2a4b477d0aa9'}
print('4 2a4b477d0aa9 at (13,8): exact leftover r=2, two true squares coprime with quadratic')

def check(tag,p,t,table,guard=None,bad=None):
 global total,regular,exact_bad
 ff=place(tag,p,t);total+=ff.degree()
 assert tag not in closed
 closed.add(tag)
 if guard is not None:
  z=guards[guard]
  assert divmod(z.a[0],ff)[1]==0 and divmod(z.d,ff)[1]!=0
 C=4752*t**5-5280*t**4+1800*t**3-240*t**2+1
 H=rp(ZZ([2,3-40*t,-2*C,-528*t**5]),p)
 assert H.degree()==3
 rr=sorted((int(r),n)for r,n in H.roots())
 assert rr==[(x,1)for x in sorted(table)]
 records={}
 for r,n in rr:
  ans,rec=modprog(p,t,r)
  assert rec==table[r],(tag,p,t,r,rec)
  records[r]=rec
  if ans is None:
   assert r==bad and guard is not None
   exact_bad+=1
   if rec=='pi':
    assert guard=='pi'
   elif rec=='sum calibration':
    assert guard=='sum calibration'
   elif rec[0]=='secant':
    assert guard=='second secant' and rec[1]!=0
   else:
    assert guard=='old square recovery' and rec==('old square zero',True,True)
  else:
   assert rec[3:]==(0,0)
   assert rec[0]==2 or rec[1]==5 or rec[2]==5
   regular+=1
 assert len([r for r in records if r==bad])==(guard is not None)
 print(ff.degree(),tag,'at', (p,t),':',records)

R=(2,5,5,0,0)
check('eaedb31767de',73,57,{42:R,57:R,72:'pi'},'pi',72)
check('ca456175e975',53,43,{20:R,25:('secant',5),31:R},'second secant',25)
check('a89caf24c341',37,30,{7:R,25:R,31:'sum calibration'},'sum calibration',31)
check('c96ab2cb29ff',59,58,{24:R,31:(1,5,5,0,0),47:R})
check('e363c8613475',41,20,{22:R,29:R,33:('old square zero',True,True)},'old square recovery',33)
check('7c8800a86527',31,27,{4:R,8:R,29:('old square zero',True,True)},'old square recovery',29)
check('734a644aaae3',37,2,{14:(2,4,5,0,0),19:R,26:(2,4,5,0,0)})
check('0b512285e3c6',53,7,{6:R,8:R,23:(2,5,4,0,0)})
check('a148608bfef8',37,2,{14:(2,4,5,0,0),19:R,26:(2,4,5,0,0)})
assert (total,regular,exact_bad)==(395,23,5)
remaining='3bac9a4848c6 d4356fb68470 192fce8a490a 5ffca749504e'.split()
assert sorted(factor(z).degree()for z in remaining)==[5,20,23,23]
already='56a8fafed6e9 83b97b859aa5 73c29aee959f'.split()
assert sum(factor(z).degree()for z in already)==6
assert closed|set(remaining)|set(already)=={signature(g)[:12]for g in GF}
assert len(closed)==10
A0=132*(2*t)**5-330*(2*t)**4+300*(2*t)**3-120*(2*t)**2+20*(2*t)-1
assert t*A0==factor(already[0])*factor(already[1])*factor(already[2])
assert G.degree()==6+total+sum(factor(z).degree()for z in remaining)
print('ten guard fields, total degree 395 excluded; 23 regular physical-component tests and five exact bad components')
print('only four exceptional fields retained (degree 71):',' '.join(remaining))
