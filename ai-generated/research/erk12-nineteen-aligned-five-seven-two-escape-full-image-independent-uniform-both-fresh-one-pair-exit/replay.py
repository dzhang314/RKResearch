import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/"erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-zero-pool-both-repeat-no-cross-exit"))

from gates import *
C=flint.fmpq_mpoly_ctx.get(['t','u','X']);t,u,X=C.gens();p=2*t;q=1-2*u
f=X**2*(X-p)**2;g=(1-X)**2*(X-q)**2
def intX(h,k):
    d={}
    for (i,j,l),v in h.to_dict().items():
        if k==0:d[(i,j,0)]=d.get((i,j,0),flint.fmpq(0))+v/(l+1)
        else:d[(i,j,l+k)]=v/math.prod(range(l+1,l+k+1))
    return C.from_dict(d)
Lden=intX(g*intX(f,2),0);Lnum=intX(g*intX(X*f,2),0)
ZC=flint.fmpz_mpoly_ctx.get(['t','u','a']);tz,uz,a=ZC.gens()
def ints(ps,ctx=ZC):
    den=math.lcm(*(int(v.q)for h in ps for v in h.to_dict().values()))
    ds=[{k[:len(ctx.gens())]:int(v.p)*(den//int(v.q))for k,v in h.to_dict().items()}for h in ps]
    h=math.gcd(*(v for d in ds for v in d.values()))
    return [ctx.from_dict({k:v//h for k,v in d.items()})for d in ds]
Ld,Ln=ints([Lden,Lnum])
assert Ln==3960*tz**2*uz**2-1320*tz**2*uz+132*tz**2-1760*tz*uz**2+528*tz*uz-48*tz+220*uz**2-60*uz+5
assert Ld==10560*tz**2*uz**2-3960*tz**2*uz+440*tz**2-3960*tz*uz**2+1320*tz*uz-132*tz+440*uz**2-132*uz+12

def prim(h,ctx):
    d={k[:len(ctx.gens())]:int(v)for k,v in h.to_dict().items()};g=math.gcd(*d.values());return ctx.from_dict({k:v//g for k,v in d.items()})
Tz=flint.fmpz_mpoly_ctx.get(['t','u']);tt,uu=Tz.gens()
Dder=lambda x:660*x**4-1320*x**3+900*x*x-240*x+20
# Null forward model pi from reflected fresh functional ell_r.
r=a
Bi=[[1680,-30240,151200,-277200,166320],[-30240,529200,-2570400,4573800,-2661120],[151200,-2570400,12146400,-21067200,11975040],[-277200,4573800,-21067200,35758800,-19958400],[166320,-2661120,11975040,-19958400,10977120]]
ell=[1-r]+[j*(2*uz)**(j-1)for j in range(2,6)]
pi=[sum((Bi[j][i]*ell[i]for i in range(5)),ZC.constant(0))for j in range(5)]
p=2*tz;pp=sum((pi[j]*p**(j+1)for j in range(5)),ZC.constant(0));pd=sum(((j+1)*pi[j]*p**j for j in range(5)),ZC.constant(0));p1=pi[0]
Dlambda=132*Ln**5-330*Ln**4*Ld+300*Ln**3*Ld**2-120*Ln**2*Ld**3+20*Ln*Ld**4-Ld**5
Pilambda=sum((pi[j]*Ln**(j+1)*Ld**(4-j)for j in range(5)),ZC.constant(0))
C1=Df(p)*Pilambda-pp*Dlambda
# exact remove lambda-p factor (nonzero); maybe D(p) further factor
C1,rem=divmod(C1,Ln-p*Ld);assert not rem
# rank3 + tail L' root x=lambda implies polynomial quadratic lacking rho_f
C2=((Ln-p*Ld)*pp-Ln*p*Df(p)*p1)*pd+Ln*p*pp*Dder(p)*p1

assert C1.degrees()==(12,12,1) and C2.degrees()==(12,10,2)
H=C1.resultant(C2,'a');assert H.degrees()==(36,26,0)
guard=tz*uz**2*Df(p)*Ln**2*(p*Ld-Ln)
H0,rem=divmod(H,guard);assert not rem and H0.degrees()==(23,18,0)
HH=prim(H0,Tz);assert HH.degrees()==(23,18)

import flint,itertools,math
C=flint.fmpz_mpoly_ctx.get(['t','u','k','X']);t,u,k,X=C.gens();p=2*t;r=1-u;q=1-2*u
D=lambda x:132*x**5-330*x**4+300*x**3-120*x*x+20*x-1
Dd=lambda x:660*x**4-1320*x**3+900*x*x-240*x+20
xs=[t,p,r,q];ys=[t**3,-4*t**3,k,-4*k]
Delta=math.prod(xs[i]-xs[j] for i in range(4)for j in range(i))
R=C.constant(0)
for i,v in enumerate(xs):
    den=math.prod(v-h for j,h in enumerate(xs) if i!=j)
    quo,rem=divmod(Delta,den);assert not rem
    R+=ys[i]*quo*math.prod(X-h for j,h in enumerate(xs)if i!=j)
def ev(R,X0):
    d={}
    for (i,j,h,n),v in R.to_dict().items():d[(i,j,h,0)]=d.get((i,j,h,0),0)+int(v)*X0**n
    return C.from_dict(d)
R0=ev(R,0);R1=ev(R,1);Rd0=ev(R.derivative('X'),0);Rd1=ev(R.derivative('X'),1)
Rp=-4*t**3*Delta;Rq=-4*k*Delta
Ef=t*Dd(p)*R0**2+Rp*((20*t-1)*R0+t*Rd0)
Er=u*Dd(q)*R1**2+Rq*((20*u-1)*R1-u*Rd1)

assert Ef.degrees()==(17,10,2,0) and Er.degrees()==(12,15,2,0)
G=Ef.resultant(Er,'k');assert G.degrees()==(54,42,0,0)
guard=t**20*u**8*(t+u-1)**4*(t+2*u-1)**4*(2*t+u-1)**4*(2*t+2*u-1)**4
G0,rem=divmod(G,guard);assert not rem and G0.degrees()==(18,18,0,0)
GG=prim(G0,Tz)
T=GG.resultant(HH,'u');assert T.degrees()==(738,0)
P=prim_uni(flint.fmpz_poly([int(T.to_dict().get((i,0),0))for i in range(739)]))
print('uniform two fresh derivative gates; strip early guards to (18,18), tail resultant degree738')
verify_patterns(P,[(17,[1,4,72,158,503]),(23,[2,3,4,12,26,299,392]),(31,[2,16,17,39,45,49,82,488])])
pr,t0,u0,k0=43,11,2,37
hp=fm(P,pr);assert hp.degree()==738 and hp(t0)==0 and hp.derivative()(t0)!=0
gg=m2u(GG,pr,1,{0:t0});hh=m2u(HH,pr,1,{0:t0})
assert gg.degree()==18 and hh.degree()==18 and aslist(gg.gcd(hh))==[(-u0)%pr,1]
ef=m2u(Ef,pr,2,{0:t0,1:u0});er=m2u(Er,pr,2,{0:t0,1:u0})
assert ef.degree()==er.degree()==2 and aslist(ef.gcd(er))==[(-k0)%pr,1]
RF=m2u(R,pr,3,{0:t0,1:u0,2:k0})
assert aslist(RF)==[38,15,31,31]
x=flint.nmod_poly([0,1],pr);DD=Df(x)
assert DD.degree()==5 and DD.gcd(DD.derivative()).degree()==0
ln=evalN(Ln,t0,u0,pr);ld=evalN(Ld,t0,u0,pr)
assert ld and ln*pow(ld,-1,pr)%pr==35
J3=(x-2*t0)*(x-(1-2*u0))*(ld*x-ln);K=(42*x*x*(1-x)**2*DD.derivative())%DD
cols=[(RF*J3*x**j)%DD for j in range(3)]+[K]
M=flint.nmod_mat([[int(c[i]) for c in cols]for i in range(5)],pr)
assert M.tolist()==[[14,27,20,4],[39,33,14,17],[3,11,25,11],[8,30,31,30],[38,17,8,28]] and M.rank()==4
print('degree738 good place43 t11,u2,k37, lambda35; inactive Cauchy matrix rank4')
print('uniform both-fresh exactly-one complete middle pair excluded')
