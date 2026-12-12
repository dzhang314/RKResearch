import sympy as sp
S,x,r,v=sp.symbols("S x r v");q=sp.Rational
X=[1,2,2,S,S]
V=[1,-4,0,S*S*(2-S),0]
W=[0,0,-q(4,3),S*S*(S-1)*(3*S-7)/3,-S**3*(3*S*S-15*S+20)/12]
B=lambda x,v:sp.Matrix([x,x*x,x**3,v,x**4+q(1,5)*(x-1)*v])
g=lambda x,v:sp.Matrix([q(1,2)*(x*x-v),q(1,3)*(x**3-v),q(1,4)*(x**4+(x-2)*v),(1-x)*v,q(1,5)*(x**5+v*(x*x+x-3))])
M=sp.Matrix.hstack(*(B(a,b)for a,b in zip(X,V)));Mi=M.inv()
U=sp.Matrix([[(a-1)*b for a,b in zip(X,V)]])*Mi
wb=lambda a,b:sp.factor((U*g(a,b))[0])
T=3*S*S-15*S+20
H=r*r*(2-r)-2*r*(r-1)*(r-S)/(2-S)
C0=[];E0=[]
for ff,fr,s0 in (([z**5 for z in X],r**5,x**6/6),([z*z*h for z,h in zip(X,V)],r*r*v,sp.S.Zero),(W,wb(r,v),sp.S.Zero)):
 A=sp.Matrix([ff])*Mi
 adv=lambda a,b:(A*g(a,b))[0]
 l2=sp.cancel((adv(2,0)-s0.subs(x,2))/W[2])
 ls=sp.cancel((adv(S,0)-s0.subs(x,S))/W[4])
 L=sp.cancel(((S-x)*l2+(x-2)*ls)/(S-2))
 E=sp.cancel(fr-(A*B(r,v))[0]-((r-1)*v-(U*B(r,v))[0])*L)
 C0.append(sp.factor(sp.cancel(adv(x,0)-s0-L*wb(x,0))))
 E0.append(E)

Bstar=(2*S-5)*r-(S-2)*(3*S-5)
Gamma=(-9*S**3*r+18*S**3+6*S*S*r*r+21*S*S*r-66*S*S-18*S*r*r+8*S*r+60*S+8*r*r-20*r)
T0=r*Gamma/(12*S*(r-1)*Bstar)
Dw=sp.factor((r-1)*H-(U*B(r,H))[0])
WW=sp.factor(wb(r,0)+T0*Dw)

Ke=-3*S*r*r+15*S*r-20*S+2*r**3-9*r*r+10*r
assert sp.cancel(C0[0].subs(x,r)-r*r*(r-S)*(r-2)*Gamma/(12*T))==0
assert sp.cancel(E0[0].subs({x:r,v:H},simultaneous=True)+S*r*(r-1)*(r-2)*(r-S)*Bstar/T)==0
assert sp.cancel(Dw+5*r*(r-1)*(r-2)*(r-S))==0
assert sp.cancel(WW+r**3*T*Ke/(12*S*Bstar))==0
d0=[sp.cancel(f.subs({x:4,S:3}))for f in C0]
e0=[sp.cancel(f.subs({x:4,r:4,S:3,v:-8}))for f in E0]
assert d0==[0,-32,-32] and e0==[0,96,96] and H.subs({S:3,r:4})==-8
assert wb(4,0).subs(S,3)==q(112,3) and Dw.subs({r:4,S:3})==-120
Wsing=q(112,3)-120*q(1,3)
assert Wsing==-q(8,3)
d5s=lambda x:132*x**5-330*x**4+300*x**3-120*x*x+20*x-1
FFs=lambda x:x*d5s(x)
assert 1+Wsing*(-q(3,4)*FFs(q(1,2))+q(24,54)*FFs(q(3,4)))==q(295,288)
print("exact actual clean-ninth W and singular affine-marker defect 295/288")


from flint import fmpq_mpoly_ctx
C=fmpq_mpoly_ctx.get(('S','r'));S,r=C.gens()
d5=[-1,20,-120,300,-330,132]
P=lambda X:sum((c*X**i*r**(5-i)for i,c in enumerate(d5)),C.constant(0))
T=lambda S:3*S*S-15*S+20
Q=(3*S*S-4*S-8)*r*r+(-9*S**3+29*S*S-28*S+20)*r+18*S**3-66*S*S+60*S
Bstar=(2*S-5)*r-(S-2)*(3*S-5)
H=-3*S*r*r+15*S*r-20*S+2*r**3-9*r*r+10*r
M0=8*S**3*Bstar*(S-2)*r**3-H*(S*S*T(S)*(S-r)*P(2)+8*(r-2)*P(S))
M,rem=divmod(M0,S-2);assert rem==0
J=M.resultant(Q,'S')

from flint import fmpq
for z,exp in [(fmpq(4),S-3),(fmpq(8,3),S-fmpq(8,3)),(fmpq(5,2),S*(S-fmpq(5,2)))]:
 assert Q.compose(S,C.constant(z)).gcd(M.compose(S,C.constant(z)))==exp
assert M.degrees()==(5,9) and Q.degrees()==(3,2) and J.degrees()==(0,35)
cut=(r-4)*(3*r-8)*(3*r*r-14*r+20)*(2*r-5)**2*r**4*(r-2)**4
Jv,R=divmod(J,cut)
assert R==0 and Jv.degrees()==(0,21)
print('exact degree-35 projection with all guarded exceptions, ordinary degree 21',flush=True)


from itertools import combinations
from math import prod
from flint import fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx
def inspect(p):
 P=fmpz_mod_poly_ctx(p)
 roots=sorted(int(a) for a,m in P(d5).roots()if m==1)
 assert len(roots)==5 and all(x not in (0,1)for x in roots)
 def fp(x):
  return int(x.numerator)*pow(int(x.denominator),-1,p)%p
 j=P([sum(fp(vv) for (i,k),vv in Jv.to_dict().items()if k==l)%p for l in range(22)])
 factors=j.factor()[1]
 assert j.degree()==21 and j.gcd(j.derivative()).degree()==0
 assert sorted((q.degree(),m)for q,m in factors)=={1697:[(1,1),(1,1),(9,1),(10,1)],113:[(10,1),(11,1)],181:[(1,1),(3,1),(17,1)]}[p]
 stat=0
 for ff,m in factors:
  F=fq_default_ctx(p,4*ff.degree(),var='b');Z=fq_default_poly_ctx(F);z=Z.gen()
  Jr=Z([F(int(vv))for vv in ff.coeffs()])
  zrs=Jr.roots()
  assert len(zrs)==ff.degree() and all(m==1 for _,m in zrs)
  rr=zrs[0][0]
  def spec(f):
   out=[F(0)for _ in range(f.degrees()[0]+1)]
   for (i,k),vv in f.to_dict().items():out[i]+=F(fp(vv))*rr**k
   return Z(out)
  q,k=map(spec,(Q,M));sy=q.gcd(k)
  assert [q.degree(),k.degree(),sy.degree()]==[3,5,1]
  s=-sy[0]/sy[1]
  Ts=3*s*s-15*s+20
  Dd=(2*s-5)*rr-(s-2)*(3*s-5)
  assert rr not in (0,1,2,s) and s not in (0,1,2,4) and Ts!=0 and Dd!=0
  t0=1/rr
  xx=((s-4)*z*z+6*z-2*s).roots()
  assert len(xx)==2 and all(m==1 for _,m in xx)
  FF=lambda x:x*sum((F(c)*x**i for i,c in enumerate(d5)),F(0))
  x5=2*t0;x7=s*t0
  n5=-F(3)*FF(x5)/4
  n7=-F(12)*FF(x7)/(s**3*Ts)
  n=lambda x:n5+(x-x5)*(n7-n5)/(x7-x5)
  for j0 in (0,1):
   t=1-t0*xx[j0][0];u=1-t0*xx[1-j0][0]
   assert t!=0 and u!=0 and t!=u
   pp=(3*z*z-4*(t+u)*z+6*t*u).roots()
   assert len(pp)==2 and all(m==1 for _,m in pp)
   for pp0,_ in pp:
    den=(t-pp0)*(pp0-2*u)-pp0*u
    assert den!=0 and pp0 not in (0,t,u,2*u,2*t)
    a=-t*pp0*u/den
    gs=[x5,x7,F(1),1-t,1-u,1-pp0,1-a]
    def Leg(z):return ((924*z-2772)*z+3150)*z**4-1680*z**3+420*z*z-42*z+1
    aaG=[(prod(F(k)-x for x in gs),(1-F(k))*Leg(F(k))*n(F(k)))for k in roots]
    T0=[[g,h,F(k)*g]for (g,h),k in zip(aaG,roots)]
    det=lambda M:M[0][0]*(M[1][1]*M[2][2]-M[1][2]*M[2][1])-M[0][1]*(M[1][0]*M[2][2]-M[1][2]*M[2][0])+M[0][2]*(M[1][0]*M[2][1]-M[1][1]*M[2][0])
    assert any(det([T0[i]for i in idx])!=0 for idx in combinations(range(5),3))
    stat+=ff.degree()
 assert stat==84
 print('split prime',p,': all 21 guarded scales and 84 orientation/root hulls excluded',flush=True)
for p0 in (1697,113,181):inspect(p0)
