from pathlib import Path
from hashlib import sha256
from flint import fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx
from itertools import combinations
from functools import reduce
base=Path(__file__).resolve().parent.parent
old=base/'erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-same-specials-exit'/'replay.py'
assert sha256((old.parent/'SHA256SUMS').read_bytes()).hexdigest()=='77422564ef069f18b6d7b98a1703ac66cb19c727d02c3694b61a5997b0532a53'
assert sha256(old.read_bytes()).hexdigest()=='ffed87b4da536072cbc6eb654c0bdca9e7b7ffb997b7e10d3383acc75419f88d'
data={}
block='from itertools import permutations\nfrom functools import reduce\n'+old.read_text().split('def f(x):',1)[1].split('def main(',1)[0]
block=block.replace('return x*x*(2-x)','def f(x):return x*x*(2-x)',1)
exec(compile(block,str(old),'exec'),data)
fit,inv,solve,det,W,f,wh=[data[n]for n in ('old','inverse','solveMat','det','W','f','wh')]
D5=lambda u:132*u**5-330*u**4+300*u**3-120*u*u+20*u-1
H0=lambda X,t:2+(3-40*t)*X-2*(4752*t**5-5280*t**4+1800*t**3-240*t*t+1)*X**2-528*t**5*X**3

def test(mode,p,t0,k):
 F=fq_default_ctx(p,2,var='u');Z=fq_default_poly_ctx(F);X=Z.gen()
 data.update(F=F,Z=Z,X=X,zero=Z(0))
 t=F(t0);A,B=D5(2*t),D5(t)
 if A==0 or t==0:return None
 if mode=='quadratic':
  kap=176*t**5/A;Q=(H0(X,t)-3*A*kap*f(X)).monic()
  assert Q.degree()==2
 elif mode=='r2':
  j=F(k);kap=(-4/(A*j)+2112*t**5/A)/12
  Q=X*X-j*(20*t-2)*X+j
 else:
  r=F(k);assert r not in (F(0),F(2))
  kap=H0(r,t)/(3*A*f(r))
  H=H0(X,t)-3*A*kap*f(X)
  cd,rr=divmod(H,X-r);assert rr==0 and cd.degree()==2
  Q=cd.monic()
 H=H0(X,t)-3*A*kap*f(X);Jh,rr=divmod(4*H/A,Q);assert rr==0
 hr=Q.roots();assert len(hr)==2 and all(n==1 and x not in (F(0),F(1),F(2))for x,n in hr)
 S,L=[x for x,m in hr];j=Q[0];e=-Q[1];xi=(e-2)/j;gamma=20-8*e+3*j
 assert Q(2)!=0 and (1-2*xi)!=0
 P=-4*D5(t*X)/(3*A);m=F(1)/3+(A+4*B)*(X-2)/(3*A)+kap*(X-1)*(X-2)
 D=-3*X+(16*B-5*A)/A+12*kap*(X-1)
 N,re=divmod(12*P+X**3*(3*X*X-15*X+20),X-2);assert re==0 and N-f(X)*D==(X-1)*Q*Jh
 d,d0=D[1],D[0]
 if mode=='quadratic':
  a=Jh[0];zz=(d0+2*d-xi*a*gamma/4)/(a*(1-2*xi));dd=d
  cp=a*(2*zz-gamma/4)
 else:
  a=Jh[1];r=-Jh[0]/a
  zz=-(d0+2*d+a*gamma*(xi*r-1)/4)/(a*r*(1-2*xi))
  dd=d-a*zz;cp=a*r*(gamma/4-2*zz)
 pi=cp/dd
 T=X*X-(2+xi*pi)*X+pi
 assert T.gcd(X*(X-1)*(X-2)*Q*D*Jh).degree()==0
 assert X*D-Jh*(zz*(X-2)+gamma/4)==dd*T
 tr=T.roots();assert len(tr)==2 and all(n==1 for _,n in tr)
 y,z=[u for u,n in tr];vy,vz=N(y)/D(y),N(z)/D(z)
 dy,dz=5*(y-2)*(vy-f(y))/4,5*(z-2)*(vz-f(z))/4
 assert dy!=0 and dz!=0
 def interp(xs,ys):
  o=Z(0)
  for a,b in zip(xs,ys):
   q=Z(b)
   for c in xs:
    if a!=c:q=q*(X-c)/(a-c)
   o+=q
  return o
 R0=interp([F(1),F(2),S,L],[F(1),F(-4),f(S),f(L)])
 R1=interp([F(1),F(2),S,L],[F(0),F(0),3*S*wh(S)/(2*f(S)),3*L*wh(L)/(2*f(L))])
 R2=interp([F(1),F(2),S,L],[F(0),F(0),-(S-2)*wh(S)/f(S),-(L-2)*wh(L)/f(L)])
 ss=[(y,vy,W(y,vy)),(z,vz,W(z,vz))]
 qmat=[[v*R1(x)-3*x*w/2,v*R2(x)+(x-2)*w]for x,v,w in ss]
 pars=solve(qmat,[v*v-v*R0(x)for x,v,w in ss]);assert pars is not None
 k,u=pars
 Rr=R0+k*R1+u*R2;qq=-3*k*X/2+u*(X-2)
 checks=[]
 for sh in (False,True):
  s,l=(L,S)if sh else (S,L)
  K0,K1,AA,BB,EE,FF=fit(s,l)
  for rev in (False,True):
   ds=ss[::-1]if rev else ss
   v,head,_=ds[0];w,head2,_=ds[1]
   mat=[]
   for i in range(3):
    ell=(AA[i](v)+BB[i](v)*head)/(K0(v)+K1(v)*head)
    assert AA[i](w)+BB[i](w)*head2==ell*(K0(w)+K1(w)*head2)
    mat.append([BB[i]-ell*K1+ell*(X-2)**2*D/12,*[Z(EE[i](x)+FF[i](x)*h)for x,h,g in ds],
                AA[i]-ell*K0-ell*(X-2)**2*N/12])
   mat.append([(X-2)*D,*[Z(15*(x-2)*(h-f(x)))for x,h,g in ds],-(X-2)*N])
   cut=(X-1)*(X-2)**2*Q*T
   q10,rr=divmod(det(mat),cut);assert rr==0 and q10.degree()==2
   old=[F(1),S,L,y,z]
   assert all(inv([[w(xx)for w in row[:-1]]for row in mat[:3]]) is not None for xx in old)
   rs=q10
   for ids in combinations(range(4),3):
    a0=[mat[i]for i in ids]
    d0=det([a[:-1]for a in a0]);n0=det([[-a[-1],*a[1:-1]]for a in a0])
    qq0=n0*n0-d0*n0*Rr-qq*d0*(P*d0-m*n0)
    zz0,r0=divmod(qq0,cut);assert r0==0
    rs=rs.gcd(zz0)
   assert rs.degree()==0
   checks.append(str(q10.monic()))
 return (str(Q),str(T),checks)

C=fmpz_mod_poly_ctx(17);x=C.gen()
assert (D5(2)-2*D5(1))%17==0
H=H0(x,1)-3*D5(2)*f(x)*pow(4,-1,17)
assert H.degree()==3
r=[int(a)for a,e in H.roots()if e==1]
assert r==[4,6,14] or sorted(r)==[4,6,14]
for S,L in combinations(r,2):
 j=S*L%17;e=(S+L)%17;xi=(e-2)*pow(j,-1,17)%17
 assert (20-8*e+3*j)%17!=0
 assert {frozenset((y,z))for y,z in combinations([1,*r],2)if (y+z-2-xi*y*z)%17==0}=={frozenset((S,L))}
print('identically zero D: earlier harmonic pair is the only permissible late residue pair, with nonzero gamma')
assert (528*8**4-528*8**3+180*8**2-24*8+1)%13==0
assert (2112*8**3-1584*8**2+360*8-24)%13!=0
for mode,p,t,k,q,late,b in [
 ('quadratic',11,4,None,'x^2 + 5*x + 4','x^2 + 4*x + 5','x^2 + 3*x + 5'),
 ('r2',13,8,2,'x^2 + 9*x + 2','x^2 + 6*x + 5','x^2 + 9*x + 7'),
 ('generic',11,1,3,'x^2 + 7*x + 9','x^2 + 6*x + 8','x^2 + 6*x + 2')]:
 assert test(mode,p,t,k)==(q,late,[b]*4)
 print(f'{mode}: (p,t,harmonic parameter)=({p},{t},{k}); all four paired orderings, unit tenth leader and square gcd 1')
print('distinct late: finite parameter for degree2 and leftover2; generic pair (t,r) in a proper algebraic subset')
