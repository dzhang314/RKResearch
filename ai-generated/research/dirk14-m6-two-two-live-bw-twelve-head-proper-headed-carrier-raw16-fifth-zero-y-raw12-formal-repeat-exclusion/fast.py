"""FLINT padded resultants with explicit saturation by original nonzero factors."""
"""Exact rational-function gates and FLINT padded resultants."""
import sympy as s
from constants import report,GCD_EXP
from sympy.polys.fields import field
K,x,u,w=field('x u w',s.QQ)
q=x*x-4*x+1; m=(x-2)*(2*x-1); d=5*x*x-14*x+5
y=-x*(x+1)/q
p0=-x*(x+1)/(5*m); k=6*(x-1)**2/(5*m); mu=q/(10*m)
a0=p0-y
A=1-(1+w)*(k+mu/w)
v=y+(1+w)*(u-y)
alpha=lambda z:k*z+a0
def h3(z):return z*z/4-(x+1)*z/3+x/2
def jp(z):return z**3/5-(1+x+y)*z*z/4+(x+y+x*y)*z/3-x*y/2
def kp(z):return z**4/6-(1+x+y)*z**3/5+(x+y+x*y)*z*z/4-x*y*z/3
def jl(z):return kp(z)-u*jp(z)
def J5(z):return z*z*jl(z)
def L(z):return z*z*h3(z)
DD=u-y-alpha(v)
N=w*u*(u-1)*(u-x)*(u-y)-L(u)
NZ=(1+w)*mu*N*(v-x)/(u*(u-x))
Dk=NZ+mu*(v-1)*(v-x)*(v-y)-DD*h3(v)
E=L(K.one); Y=L(y)

Ka,xa,wa=field('x w',s.QQ)
def specialize(z):
    # Independent nested Horner in u, after reconstructing the two-variable constants.
    def ev(g):
        z=[]; n=g.degrees()[1]
        for j in range(n+1): z.append(Ka.zero)
        for (i,j,k),c in g.items(): z[j]+=c*xa**i*wa**k
        R=Ka.zero
        for f in z[::-1]:R=R*U2+f
        return R
    return ev(z.numer)/ev(z.denom)
Ra=xa*xa-4*xa+1; ma=(xa-2)*(2*xa-1)
ya=-xa*(xa+1)/Ra; pa0=-xa*(xa+1)/(5*ma); ka=6*(xa-1)**2/(5*ma); mua=Ra/(10*ma)
AA=1-(1+wa)*(ka+mua/wa)
U2=(ya+(1+wa)*(pa0-ya))/AA
def q6(z):
    return z**5/7-(1+x+y)*z**4/6+(x+y+x*y)*z**3/5-x*y*z*z/4 - (u+v)*kp(z)+u*v*jp(z)
def Ip6(z):return z*z*q6(z)
Bv=-v*v*NZ/DD
Z4=[K.one,y,u,v]
BB=[-E,-Y,N,Bv]

from flint import fmpz_mpoly_ctx
from math import lcm
ctx=fmpz_mpoly_ctx.get(('x','w'),'lex')
X,W=ctx.gens()
def CC(z):
 p=specialize(z).numer
 d=lcm(*(int(c.denominator) for c in p.values()))
 return ctx.from_dict({a:int(c*d) for a,c in p.items()})
F,rem=divmod(CC(Dk),W**2*X**2*(X+1))
assert rem.is_zero() and F.degrees()==(14,8)
gp=X*(X-1)*(X+1)*(X-2)*(2*X-1)*W*(W+1)*(X**2-4*X+1)*(5*X**2-14*X+5)
gs=(K.zero,K.one,x,y,u,v)
for i,z in enumerate(gs):
 for a in gs[:i]:
  gp*=CC(z-a)
for z in (N,Bv,DD,A):
 gp*=CC(z)
def saturate(P,G):
 if P.is_zero():return P
 while True:
  g=P.gcd(G)
  if g.total_degree()==0:break
  q,r=divmod(P,g)
  assert r.is_zero()
  P=q
 return P

def main():
    rows=[]
    ax,om=s.symbols("a w")
    h=s.Poly(ax*ax-3*ax+1,ax)
    assert h.is_irreducible
    K0=s.QQ.alg_field_from_poly(h,alias='a')
    af=K0.unit
    def cv(p):
        out={}
        for (i,j),c in p.to_dict().items():
            i,j=int(i),int(j)
            out[(j,)]=out.get((j,),K0.zero)+K0.convert(int(c))*af**i
        return s.Poly.from_dict(out,om,domain=K0)
    flags=(X,X+1,X-2,2*X-1,X**2-X+1,X**2-4*X+1,X**2-3*X+1)
    for j,A in enumerate(Z4):
        ns=[i for i in range(4) if i!=j]
        bs=[BB[i] for i in ns]
        a,b,c=(Z4[i] for i in ns)
        M0=K.one/6; M1=A/12; M2=A*A/20
        m1=bs[0]/a*(M2-(b+c)*M1+b*c*M0)
        m2=bs[1]/b*(M2-(a+c)*M1+a*c*M0)
        m3=bs[2]/c*(M2-(a+b)*M1+a*b*M0)
        Ps=[saturate(CC(z),gp) for z in (Ip6(A),m1-m2,m1-m3)]
        assert all(not p.is_zero() for p in Ps)
        Ns=[F.resultant(p,1) for p in Ps]
        R=Ns[0].gcd(Ns[1]).gcd(Ns[2])
        P=X**0
        for f,n in zip(flags,GCD_EXP[j]):
            P*=f**n
        ret,r=divmod(R,P)
        assert r.is_zero() and ret.total_degree()==0 and not ret.is_zero()
        ff=cv(F)
        for p in Ps:
            ff=s.gcd(ff,cv(p)).monic()
        rows.append(([tuple(map(int,p.degrees())) for p in Ps],
                     [int(p.degrees()[0]) for p in Ns],ff.degree()))
    report(rows)

if __name__=="__main__":
    main()
