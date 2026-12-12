import sympy as sp
x,v,S=sp.symbols('x v S')
F=x*x*(2-x)
X=[1,2,2,S];V=[1,-4,0,S*S*(2-S)]
fp=lambda x,v:sp.Matrix([x,x*x,x**3,v,x**4+sp.Rational(1,5)*(x-1)*v])
gg=lambda x,v:sp.Matrix([(x*x-v)/2,(x**3-v)/3,(x**4+(x-2)*v)/4,(1-x)*v,(x**5+v*(x*x+x-3))/5])
M=sp.Matrix.hstack(*(fp(a,b)for a,b in zip(X,V)))
taps=M[:4,:].inv()*gg(x,v)[:4,:]
assert sp.cancel((M[4:,:]*taps-gg(x,v)[4:,:])[0]+(x-S)*(x-2)*(v-F)/5)==0
assert sp.cancel(taps[3].subs(v,F))==0
assert sp.cancel((sp.Matrix([[(a-1)*b for a,b in zip(X,V)]])*taps).subs(v,F)[0]-x*x*(x-1)*(3*x-7)/3)==0
x,v,S,R,e,h=sp.symbols('x v S R e h')
q=sp.Rational
harm=x*x*(2-x); wh=x*x*(x-1)*(3*x-7)/3; wv=(14-3*x*x-3*x)/12
W=sp.expand(wh+wv*(v-harm))
L0=x*(x-1)*(x-2)*(x*x-e*x+h)
basis=lambda x,v:sp.Matrix([x,x*x,x**3,v,x**4+q(1,5)*(x-1)*v])
rhs=lambda x,v:sp.Matrix([(x*x-v)/2,(x**3-v)/3,(x**4+(x-2)*v)/4,(1-x)*v,(x**5+v*(x*x+x-3))/5])
def fit(ffH,gamma):
 s=sp.rem(sp.expand(ffH-gamma*harm),L0,x)
 a5=q(5,4)*sp.Poly(s,x).nth(4)
 rr=sp.Poly(sp.expand(s-(x-2)*a5*harm/5),x)
 return sp.Matrix([[rr.nth(1),rr.nth(2),rr.nth(3),gamma-a5/5,a5]])
gh=-(x-1)*(3*x-7)/3-(x-1)*(x*x-e*x+h)/(3*(4-2*e+h))
VV=harm-4*(x-1)*(x*x-e*x+h)/(4-2*e+h)
assert sp.cancel(((x-2)*W-v*gh).subs(v,VV)+(VV-harm)*(VV+x*(3*x*x-15*x+20))/12)==0
Cs=[];fos=[];out=[]
for i,(fh,gm,sc,cL) in enumerate(zip((x**5,x*x*harm,wh),(0,4,q(-1,3)),(x**6/6,0,0),(-1,3,0))):
 co=fit(fh,gm)
 Adv=sp.expand((co*rhs(x,v))[0])
 C=sp.expand(Adv-sc-cL*W)
 assert sp.cancel(C.subs({x:2,v:0}))==0
 Cs.append(C);fos.append(co)
 # Find base cubic: at harmonic nodes 1,S,R except raw clock 2,
 # C(x,f)/f is polynomial (or a rational expression that can be divided).
 PH=sp.cancel(C.subs(v,harm)/harm)
 pol=sp.rem(sp.numer(PH),x**3-(e+1)*x*x+(h+e)*x-h,x)
 rem=sp.rem(sp.denom(PH),x**3-(e+1)*x*x+(h+e)*x-h,x)
 P2=sp.rem(pol*sp.invert(rem,x**3-(e+1)*x*x+(h+e)*x-h,x),x**3-(e+1)*x*x+(h+e)*x-h,x)
 val=sp.cancel(C.subs({x:2,v:-4})/-4)
 P3=sp.cancel(P2+(val-P2.subs(x,2))*(x-1)*(x*x-e*x+h)/(4-2*e+h))
 D=sp.factor(C-v*P3)
 out.append(D)

M=sp.Matrix.hstack(*(basis(a,b)for a,b in zip((1,2,2,S,R),(1,-4,0,harm.subs(x,S),harm.subs(x,R)))))
assert sp.cancel(M.det()+sp.Rational(32,5)*R*S*(R-2)*(R-1)*(R-S)*(S-2)*(S-1))==0
U=fit((x-1)*harm,1)
assert sp.cancel((U*rhs(x,v))[0]-W)==0
assert sp.cancel(((x-1)*v-(U*basis(x,v))[0])-sp.Rational(5,4)*(x-2)*(v-harm))==0
assert sp.cancel((out[0]+out[1]).subs(v,VV)+(VV-harm)*x*(x-2)**2/6)==0


a,b=sp.symbols('a b')
Dplus=out[0]+out[1]
K=(x-2)*W-v*gh
lsc=sp.cancel(Dplus.subs({x:a,v:0})/K.subs({x:a,v:0}))
l0c=sp.cancel(out[0].subs({x:a,v:0})/K.subs({x:a,v:0}))
lsr=sp.cancel(Dplus.subs(v,VV).subs(x,a)/K.subs(v,VV).subs(x,a))
l0r=sp.cancel(out[0].subs(v,VV).subs(x,a)/K.subs(v,VV).subs(x,a))
assert sp.cancel(l0c/lsc-l0r/lsr)==0
T=lambda a:3*a*a-15*a+20
va=VV.subs(x,a)
assert sp.cancel(lsr-lsc+2*(a-2)**2*va/(T(a)*(va+a*T(a))))==0
rho=sp.cancel(l0c/lsc)
for status,pr,f0r,fplusr in [('clean',0,l0c,lsc),('raw',VV,l0r,lsr)]:
 E0=sp.cancel((x**5-(fos[0]*basis(x,v))[0]-(-1+f0r*(b-2))*q(5,4)*(x-2)*(v-harm))/((x-2)*(v-harm)))
 Ep=x-1-q(5,4)*fplusr*(b-2)
 eq=sp.factor((E0-rho*Ep).subs(v,pr).subs({x:a,b:a}))
 if status=='clean':
  assert sp.cancel(4*a*(a-2)*eq-(a*a*e-2*a*a-2*a*h+2*h))==0
 else:
  assert sp.cancel(4*a*(a-2)*eq-((2*a**3+a*a-4*a)*e+(-a**3+2*a*a-6*a+6)*h-8*a**3+10*a*a))==0
print('both original paired donor equations and opposite-status slopes: exact')
from itertools import permutations
from flint import fmpz_mod_poly_ctx
from collections import Counter
p=1697
Fp=fmpz_mod_poly_ctx(p);Z=Fp.gen()
D=Fp([-1,20,-120,300,-330,132]); labels=sorted(int(x)for x,m in D.roots()if m==1)
assert labels==[216,337,849,1361,1482]
inv=lambda x:pow(int(x)%p,-1,p)
F=lambda x:x*(132*x**5-330*x**4+300*x**3-120*x*x+20*x-1)
from flint import fq_default_ctx, fq_default_poly_ctx
Kf=fq_default_ctx(p,2,'j')
Kpol=fq_default_poly_ctx(Kf); zz=Kpol.gen()
def gauss(M,cnt=None):
 A=[list(row)for row in M]; r0=0
 for j in range(len(A[0])if cnt is None else cnt):
  q=next((i for i in range(r0,len(A))if A[i][j]!=0),None)
  if q is None:continue
  A[r0],A[q]=A[q],A[r0]
  m=A[r0][j]
  A[r0]=[z/m for z in A[r0]]
  for i in range(len(A)):
   if i!=r0 and A[i][j]!=0:
    m=A[i][j]
    A[i]=[u-m*v for u,v in zip(A[i],A[r0])]
  r0+=1
  if r0==len(A):break
 return A,r0


def direct(ca,cb,a,e,h):
 a,e,h=map(Kf,(a,e,h))
 q=zz**2-e*zz+h; roots=[r for r,m in q.roots()if m==1]
 assert len(roots)==2
 F=lambda y:y*y*(2-y)
 V=lambda y:F(y)-4*(y-1)*q(y)/q(2)
 bb=lambda x,v:[x,x*x,x**3,v,x**4+(x-1)*v*inv(5)]
 gg=lambda x,v:[(x*x-v)*inv(2),(x**3-v)*inv(3),(x**4+(x-2)*v)*inv(4),
                 (1-x)*v,(x**5+v*(x*x+x-3))*inv(5)]
 dot=lambda a,b:sum((u*v for u,v in zip(a,b)),Kf(0))
 for s,r in permutations(roots,2):
  xs=list(map(Kf,[1,2,2]))+[s,r]
  vs=list(map(Kf,[1,-4,0]))+[F(s),F(r)]
  ws=[Kf(0),Kf(0),Kf(-4)*inv(3)]+[u*u*(u-1)*(3*u-7)*inv(3)for u in (s,r)]
  U=[(y-1)*v for y,v in zip(xs,vs)]
  A=list(zip(*(bb(y,v)for y,v in zip(xs,vs))))
  def solve(rhs):
   B,d=gauss([list(row)+[value]for row,value in zip(A,rhs)],5)
   assert d==5
   return [row[-1]for row in B]
  def fvals(y,v,w):return [y**5+y*y*v,3*(y**5+y*y*v)*inv(2)+w,y**5]
  old=list(zip(*(fvals(y,v,w)for y,v,w in zip(xs,vs,ws))))
  prim=lambda x:[x**6*inv(6),x**6*inv(4),x**6*inv(6)]
  Va=V(a); tr=solve(gg(a,Va)); wr=dot(tr,U)
  # Separate actual old cubic intercept fit from the common slope multiplier.
  raw=[0,1,3,4]
  ps=[Kpol([]),Kpol([]),Kpol([])]; gp=Kpol([])
  for j in raw:
   y,v,w=xs[j],vs[j],ws[j]
   z=solve(gg(y,v))
   lag=(1/v)
   for k in raw:
    if k!=j:lag=lag*(zz-xs[k])/(y-xs[k])
   assert dot(z,U)==w
   for i,(ff,ll) in enumerate(zip(old,(2,3,-1))):
    ps[i]+=(dot(z,ff)-prim(y)[i]-ll*w)*lag
   gp+=(y-2)*w*lag
  KK=(a-2)*wr-Va*gp(a)
  ls=[(dot(tr,ff)-prim(a)[i]-ll*wr-Va*ps[i](a))/KK for i,(ff,ll)in enumerate(zip(old,(2,3,-1)))]
  assert ls[1]==1
  L=lambda x:[lc+s*(x-2)for lc,s in zip((2,3,-1),ls)]
  PP=lambda x:[pi(x)-m*gp(x)for pi,m in zip(ps,ls)]
  x8f=fvals(a,Va,wr);in8=bb(a,Va);u8=(a-1)*Va
  rebate=solve(in8)
  old9=solve(gg(a,Kf(0))); w9o=dot(old9,U)
  uex=u8-dot(rebate,U)
  alpha=x8f[0]-dot(rebate,old[0])-L(a)[0]*uex
  tau=-(dot(old9,old[0])-prim(a)[0]-L(a)[0]*w9o)/alpha
  assert tau!=0
  w9=w9o+tau*uex
  actual9=[m-tau*z for m,z in zip(old9,rebate)]
  for i,(ff,v8) in enumerate(zip(old,x8f)):
   assert dot(actual9,ff)+tau*v8==prim(a)[i]+L(a)[i]*w9
  zzr=((0,0),)+tuple((lab,2*lab*inv(ca)%p)for lab in labels)
  for lab,b in zzr:
   b=Kf(b)
   proj=list(zip(xs+[a,a],vs+[Va,Kf(0)],ws+[wr,w9]))
   uu=[(u-1)*v for u,v,w in proj]
   cols=list(zip(*(bb(u,v)for u,v,w in proj)))
   FFF=list(zip(*(fvals(u,v,w)for u,v,w in proj)))
   M=[list(row)+[rhs]for row,rhs in zip(cols,gg(b,Kf(0)))]
   for ff,ell,rhs in zip(FFF,L(b),prim(b)):M.append([x-ell*y for x,y in zip(ff,uu)]+[rhs])
   prior=lab in (0,ca,cb)
   ranks=(gauss([u[:-1]for u in M])[1],gauss(M)[1])
   C[('rank',prior,ranks)]+=1

C=Counter(); bad=[]
for ca,cb in permutations(labels,2):
 t=ca*inv(2)%p;a=cb*inv(t)%p
 rr,rem=divmod(F(t*Z),Z*(Z-2)*(Z-a));assert rem==0
 al0=int(rr[0]);m0=int(rr(1));D1=(int(rr[2])+3*int(rr[3])+m0)%p
 if (al0*a*(a-1)*(a-2))%p==0:
  bad.append((ca,cb,'fixed denominator'));continue
 m=D1*inv(al0)%p
 if (a*a*m-2*(a-1))%p==0:
  bad.append((ca,cb,'clean first'));continue
 C['cleanfirst']+=1
 RC=2*a**3+a*a-4*a; RD=-a**3+2*a*a-6*a+6
 coef=(RC*m+RD)%p
 if not coef:
  bad.append((ca,cb,'raw first leader'));continue
 h=4*a*(a-1)*(a-2)*inv(coef)%p;e=(2+h*m)%p
 QQ=Z*Z-e*Z+h
 vals=[int(QQ(y))for y in (0,1,2,a)]
 if any(z==0 for z in vals)or QQ.gcd(QQ.derivative()).degree()!=0:
  bad.append((ca,cb,'raw first stage guard',e,h,vals));continue
 V= a*a*(2-a)-4*(a-1)*int(QQ(a))*inv(QQ(2)) 
 if V%(p)==0 or (V+a*(3*a*a-15*a+20))%p==0:
  bad.append((ca,cb,'raw first V guard',e,h,vals));continue
 C['rawfirst']+=1
 direct(ca,cb,a,e,h)

assert not bad and dict(C)=={'cleanfirst':20,'rawfirst':20,('rank',True,(7,7)):120,('rank',False,(7,8)):120},(bad,C)
print('20 clean-first fixed labels fail the marker; 20 raw-first labels give unit reconstructions')
print('240 raw-first original row matrices: repeated clean tens duplicate, fresh clean tens incompatible')
