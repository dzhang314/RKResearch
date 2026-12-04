from pathlib import Path
import sys,os
import hashlib
base=Path(os.environ.get('RK_RESEARCH_DIR',Path(__file__).resolve().parent.parent))
prev=base/'dirk14-single-defect-sixteen-mark-real-order-twelve'
assert hashlib.sha256((prev/'SHA256SUMS').read_bytes()).hexdigest()=='16ca54e4366b94ca507b27e327910feeddd936f634fe4b9c18b10c634ea3478e'
for z in (prev/'SHA256SUMS').read_text().splitlines():
 h,n=z.split();assert hashlib.sha256((prev/n).read_bytes()).hexdigest()==h
sys.path.insert(0,str(prev))
from geometry import *
def resid(v,lim='2e-170'):
 for x in v:assert 0 in x and abs(x)<A(lim),x
al,be=A('-.1236'),A('-.0493');chi=(leg[6]+leg[7])*(O/nz((leg[6]+leg[7])(s)));X2=X*(X-s)
ks=[]
for k in range(5):
 ip=(X2*X**k).integral()
 z,rem=divmod(ip-ip(s)*chi,X2);resid(rem.coeffs());ks.append(z-al*X**k-be*X**(k+1))
mom=[O]+sole(M([[p[j]for j in range(1,6)]for p in ks]),[-p[0]for p in ks])
def nu(p):return sum((z*w for z,w in zip(p.coeffs(),mom)),Z)
r1,r2=(1-u)*s,u*s;f1,f2=oldmark[2]*s**4,oldmark[3]*s**4;wpol=[(X-r1)*(X-r2),r1*f2*(X-r1)-r2*f1*(X-r2)]
aa=sole(M([[nu(q*X**j)for j in(0,1)]for q in wpol]),[-nu(q*X**3)for q in wpol])
zz=sole(M([[nu(q*X**j)for j in(0,1)]for q in wpol]),[-nu(q*X**2)for q in wpol])
J0=P(aa+[Z,O]);J1=P(zz+[O])
def low(a,sg=1,all=False):
 t7=a*s;cc=-J0(t7)/nz(J1(t7));J=J0+cc*J1;b1=J[2]+t7;b0=J[1]+t7*b1;D=b1*b1-4*b0;assert D>0
 r8=(-b1+sg*D.sqrt())/2;r9=-b1-r8;rs=[r1,r2,t7,r8,r9];raw=[t/nz(nu(hull0(rs[:i]+rs[i+1:])))for i,t in enumerate(rs)]
 f=[w*(f1/raw[0])for w in raw];fr=[z/s**4 for z in f];r=[t/s for t in rs];b,c=r[-2:];fa,fb,fc=fr[-3:]
 e=EE(a,fa);w=WW(a,fa,B);la=w[0]/nz(e[0]);eta=[(la*j-k)/nz(fa*K3(a))for j,k in zip(e,w)]
 ZB=[q+e0*K3 for q,e0 in zip(B,eta)];ev=EE(b,fb);ew=WW(b,fb,ZB);gate=M([e,ev,ew]).det()
 if all:return rs,f,r,fr,ZB,gate
 return gate
import norm as ex
factors=ex.gate();assert len(factors)==1 and factors[0][0].degree()==18 and factors[0][1]==2
sqf=P([A(x)for x in factors[0][0].coeffs()]);A0=root(sqf,'.8664315','1e-8')
assert abs(low(A0,-1))>A(10) # conjugate branch is not the zero factor

r5,z5,r5n,z5n,BB,gate=low(A0,1,True);resid([gate,z5[0]-f1,z5[1]-f2]);mset=[Z,s,rts[4]];uu=[v for j,v in enumerate(rts)if j!=4]
r,z=r5[:2]+[s]+r5[2:4],z5[:2]+[oldmark[4]*s**4]+z5[2:4]
U=fit0(r,[T0(t)/zz for t,zz in zip(r,z)]);V=fit0(r,z);c9,f9=r5[-1],z5[-1]
kg=(f9*f9-f9*V(c9))/nz(T0(c9)-f9*U(c9));SS=U*kg-V;disc=SS(O)**2+4*kg*T0(O);assert disc>0
f20=(-SS(O)+disc.sqrt())/2;known=r+[c9,O];knownz=z+[f9,f20];K=hull0(uu);F4=fit0(uu,[-O/H_0(t)for t in uu]);level=A(-2300000)
M7=M([[K(t)*t**j for j in range(3)]+[-zz*t**j for j in range(4)]for t,zz in zip(known,knownz)]);sol=sole(M7,[-F4(t)+zz*t**4*level for t,zz in zip(known,knownz)])
F=F4+K*P(sol[:3]);L=P(sol[3:]+[level]);G=F**2+SS*F*L-kg*T0*L**2;quot,rem=divmod(G,hull0(known));resid(rem.coeffs(),'1e-145')

ttix=[.05128507,.08614937,.16562071,.30795228,.34918736,.49415597,.63483350,1.11335550,1.57939790]
rr=[root(quot,t,'1e-6')for t in ttix];allr=known+rr
def rough(t,z=None):
 z=F(t)/nz(L(t))if z is None else z
 n=[t-x for x in allr if 0 not in t-x];assert len(n)==15
 return t,kg*L(t)/nz(z*G[16]*prod(n,start=O)),z
def meas(t):return t,(H_0(t)+O/nz(F(t)))/nz(T0.derivative()(t)),Z
