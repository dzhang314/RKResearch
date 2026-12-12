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
ls=sp.cancel(Dplus.subs({x:a,v:0})/K.subs({x:a,v:0}))
l0=sp.cancel(out[0].subs({x:a,v:0})/K.subs({x:a,v:0}))
D0=sp.cancel(out[0].subs({x:b,v:0})-l0*K.subs({x:b,v:0}))
D1=sp.cancel(Dplus.subs({x:b,v:0})-ls*K.subs({x:b,v:0}))
dd=v-harm
u=q(5,4)*(x-2)*dd
E0=sp.cancel((x**5-(fos[0]*basis(x,v))[0]-(-1+l0*(b-2))*u)/((x-2)*dd))
Ec=sp.cancel(E0.subs({x:a,v:0})); Er=sp.cancel(E0.subs(v,VV))

ep=lambda z:z-1-q(5,4)*ls*(b-2)
st=lambda z:q(5,4)*(z-b)
T=lambda a:3*a*a-15*a+20
den=(a*a-7*a+12)*x*x+(a*a+4*a-20)*x-8*(a*a-3*a+1)
en=2*(a*a*x*x-a*a*x-6*a*a-9*a*x*x+14*a*x+16*a+16*x*x-32*x)
hn=-4*a*x*(a-2)*(x-1)
C0=a*e*x-a*h-2*a*x-h*x+2*h
Lraw0=sp.cancel(out[0].subs(v,VV)/K.subs(v,VV))
LrawP=sp.cancel(Dplus.subs(v,VV)/K.subs(v,VV))
assert sp.cancel(LrawP-2*x*(x-2)**2/(VV+x*T(x)))==0
assert sp.cancel(l0/ls-Lraw0/LrawP+3*(x-a)*C0/(2*a*(a-2)*x*(x-2)))==0
C1=((a-2)**2*(harm+x*T(x))-x*(x-2)**2*T(a))*(4-2*e+h)-4*(a-2)**2*(x-1)*(x*x-e*x+h)
assert sp.cancel((ls-LrawP)*T(a)*(VV+x*T(x))*(4-2*e+h)/2-C1)==0
CC=sp.Matrix([[sp.diff(C0,w)for w in (e,h)],[sp.diff(C1,w)for w in (e,h)]])
dm=-sp.Matrix([C0,C1]).subs({e:0,h:0});cm=-x*(a-2)*(x-2)
assert sp.expand(CC.det()-cm*den)==0
assert sp.expand(sp.Matrix.hstack(dm,CC[:,1]).det()-cm*en)==0
assert sp.expand(sp.Matrix.hstack(CC[:,0],dm).det()-cm*hn)==0
de1=sp.cancel(ep(a)*st(x)-ep(x)*st(a))
de2=sp.cancel(st(a)*Er-st(x)*Ec)
de=sp.cancel(D0*de1+D1*de2)
pp=sp.Poly(sp.numer(de),e,h)
assert pp.total_degree()<=1
num=pp.coeff_monomial(1)*den+pp.coeff_monomial(e)*en+pp.coeff_monomial(h)*hn
Piquot=sp.cancel(-24*T(a)*num/(sp.denom(de)*5*b*b*(x-a)*(a-b)*(b-2)*(x-1)))
assert sp.denom(Piquot)==1 and sp.degree(Piquot,x)==1
from itertools import permutations
from flint import fmpz_mod_poly_ctx
from collections import Counter

p=1697
Fp=fmpz_mod_poly_ctx(p); Z=Fp.gen()
D=Fp([-1,20,-120,300,-330,132]); labels=sorted(int(x)for x,m in D.roots()if m==1)
assert labels==[216,337,849,1361,1482]
inv=lambda x:pow(int(x)%p,-1,p)
F=lambda x:x*(132*x**5-330*x**4+300*x**3-120*x*x+20*x-1)
T=lambda a:3*a*a-15*a+20
def Pi(a,b,x):
 return (3*a**3*b**3+6*a**3*b*b*x-21*a**3*b*b-30*a**3*b*x+48*a**3*b+24*a**3*x
         -9*a*a*b**3*x-6*a*a*b**3+9*a*a*b*b*x+76*a*a*b*b+114*a*a*b*x-248*a*a*b-108*a*a*x
         +48*a*b**3*x-32*a*b**3-166*a*b*b*x+36*a*b*b-16*a*b*x+320*a*b+120*a*x
         -64*b**3*x+72*b**3+264*b*b*x-240*b*b-200*b*x)
assert sp.expand(Piquot-Pi(a,b,x))==0
print('actual independent slope equations, Cramer numerators and literal clean-tenth linear gate: exact')
D0=lambda a,x:(a*a-7*a+12)*x*x+(a*a+4*a-20)*x-8*(a*a-3*a+1)
N0=lambda a,x:2*(a*a*x*x-a*a*x-6*a*a-9*a*x*x+14*a*x+16*a+16*x*x-32*x)
H0=lambda a,x:-4*a*x*(a-2)*(x-1)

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

def direct(a,b,x,e,h):
 a,b,x,e,h=map(Kf,(a,b,x,e,h))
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
  def solve(x,v):
   G=gg(x,v)
   R,d=gauss([list(row)+[value]for row,value in zip(A,G)],5)
   assert d==5
   return [row[-1]for row in R]
  def fvals(y,v,w):return [y**5+y*y*v,3*(y**5+y*y*v)*inv(2)+w,y**5]
  old=list(zip(*(fvals(y,v,w)for y,v,w in zip(xs,vs,ws))))
  prim=lambda x:[x**6*inv(6),x**6*inv(4),x**6*inv(6)]
  ca=solve(a,Kf(0)); Awa=dot(ca,U); assert Awa!=0
  ls=[((dot(ca,F)-sv)/Awa-ell)/(a-2)for F,sv,ell in zip(old,prim(a),(2,3,-1))]
  assert ls[1]==1
  L=lambda x:[c+m*(x-2)for c,m in zip((2,3,-1),ls)]
  # Directly recover the cubic from each full old row, not the Cramer formulas.
  ps=[Kpol([]),Kpol([]),Kpol([])]
  raw=[0,1,3,4]
  for k in raw:
   y,v,w=xs[k],vs[k],ws[k]
   ts=solve(y,v)
   lag=(1/v)
   for j in raw:
    if j!=k:lag=lag*(zz-xs[j])/(y-xs[j])
   assert dot(ts,U)==w
   for i,vals in enumerate(old):
    ps[i]+=(dot(ts,vals)-prim(y)[i]-L(y)[i]*w)*lag
  ta=solve(a,Kf(0)); tv=solve(x,V(x)); Wv=dot(tv,U)
  for i,Fvals in enumerate(old):
   assert dot(tv,Fvals)==prim(x)[i]+V(x)*ps[i](x)+L(x)[i]*Wv
  # Run the actual paid system with both physical donor chronologies.
  for tail in permutations([(a,Kf(0),Awa),(x,V(x),Wv)],2):
   XII=list(zip(xs,vs,ws))+list(tail)
   dr=[(u-1)*v for u,v,w in XII]
   up=list(zip(*(bb(u,v)for u,v,w in XII)))
   fff=list(zip(*(fvals(u,v,w)for u,v,w in XII)))
   M=[list(row)+[rhs] for row,rhs in zip(up,gg(b,Kf(0)))]
   for ff,ll,rhs in zip(fff,L(b),prim(b)):
    M.append([f-ll*u for f,u in zip(ff,dr)]+[rhs])
   assert gauss([u[:-1]for u in M])[1]==7 and gauss(M)[1]==7

census=Counter(); failures=[]
for ca,aa,bb in permutations(labels,3):
 t=ca*inv(2)%p;a=aa*inv(t)%p;b=bb*inv(t)%p
 if (T(a)*a*(a-1)*(a-2)*(5-2*a))%p==0:failures.append((ca,aa,bb,'fixed guards'));continue
 l=(Pi(a,b,1)-Pi(a,b,0))%p
 if l==0:failures.append((ca,aa,bb,'leading'));continue
 x=-Pi(a,b,0)*inv(l)%p
 d=D0(a,x)%p
 if d==0:failures.append((ca,aa,bb,'Delta',x));continue
 E=N0(a,x)*inv(d)%p; H=H0(a,x)*inv(d)%p
 q=Z*Z-E*Z+H
 verts=[int(q(y))for y in [0,1,2,x]]
 if any(z==0 for z in verts[:3]):failures.append((ca,aa,bb,'Q denominator',x,verts));continue
 if q.gcd(q.derivative()).degree()!=0:failures.append((ca,aa,bb,'Q repeated',x));continue
 g=Z*Z*(Z-2)**2
 gInv=g.xgcd(q)
 gsc=gInv[0]
 assert gsc.degree()==0
 rmd=(-F(t*Z)*gInv[1]*inv(gsc[0]))%q
 m=rmd+((-F(t)-int(rmd(1)))*inv(q(1))%p)*q
 V= x*x*(2-x)-4*(x-1)*int(q(x))*inv(q(2))
 residue=(F(t*x)-V*(x-2)*int(m(x)))%p
 if residue==0:failures.append((ca,aa,bb,'marker root',x));continue
 direct(a,b,x,E,H)
 census['rank-marker']+=1
 if x in (0,1,2,a) or verts[3]==0:census['unequal bad only after marker']+=1
assert not failures and dict(census)=={'rank-marker':60},(census,failures)
print('60 good-place fixed triples: 240 original row-matrix checks over both label and recipient orders; all fail the original cubic marker')
