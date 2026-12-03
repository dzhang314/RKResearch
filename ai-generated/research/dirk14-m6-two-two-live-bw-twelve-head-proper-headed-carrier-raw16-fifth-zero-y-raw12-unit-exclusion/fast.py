"""Exact rational-function gates and FLINT padded resultants."""
import sympy as s
from sympy.polys.fields import field
from constants import report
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

Ka,a,b=field('x w',s.QQ)
def specialize(z):
    # Independent nested Horner in u, after reconstructing the two-variable constants.
    def ev(g):
        z=[]; n=g.degrees()[1]
        for j in range(n+1): z.append(Ka.zero)
        for (i,j,k),c in g.items(): z[j]+=c*a**i*b**k
        R=Ka.zero
        for f in z[::-1]:R=R*U2+f
        return R
    return ev(z.numer)/ev(z.denom)
Ra=a*a-4*a+1; ma=(a-2)*(2*a-1)
ya=-a*(a+1)/Ra; pa0=-a*(a+1)/(5*ma); ka=6*(a-1)**2/(5*ma); mua=Ra/(10*ma)
AA=1-(1+b)*(ka+mua/b)
U2=(ya+(1+b)*(pa0-ya))/AA
def q6(z):
    return z**5/7-(1+x+y)*z**4/6+(x+y+x*y)*z**3/5-x*y*z*z/4 - (u+v)*kp(z)+u*v*jp(z)
def Ip6(z):return z*z*q6(z)
Bv=-v*v*NZ/DD
Z4=[K.one,y,u,v]
BB=[-E,-Y,N,Bv]
U06=K.zero
for j,(s0,b0) in enumerate(zip(Z4,BB)):
  term=-Ip6(s0)/b0
  for k0,z0 in enumerate(Z4):
    if k0!=j:term*= -z0/(s0-z0)
  U06+=term

def at_zero(values,nodes):
  h=K.zero
  for j,(a,b) in enumerate(zip(values,nodes)):
    term=a
    for i,z0 in enumerate(nodes):
      if i!=j: term*=-z0/(b-z0)
    h+=term
  return h
chi0=at_zero([-J5(K.one)/(-E),-J5(y)/(-Y),-J5(u)/N],[K.one,y,u])
cc=chi0/((v-u)*(v-y))
bb=(a0-(v-y)*cc)/(u-y)
aa=1-bb-cc
Sigv=mu*v*(v-y)/DD
h0=-y*aa-v*bb-(v+Sigv)*cc
delta=w*(u-y)/(1+w)
G4=(-u-delta)*(u-y)*bb-v*(v-y)*cc-(u-y)*Sigv*cc-h0*a0+delta**2*u*(u-x)*y/N
G5=(h0+v)*chi0

from flint import fmpz_mpoly_ctx
from math import lcm
ctx=fmpz_mpoly_ctx.get(('x','w'),'lex')
def C(p):
 d=lcm(*(int(a.denominator) for a in p.values()))
 return ctx.from_dict({a:int(c*d) for a,c in p.items()})
X,W=ctx.gens()
L9=9*X**2*W-X**2-21*X*W+4*X+9*W-1
Mv=6*X**2*W**2+23*X**2*W-3*X**2-18*X*W**2-56*X*W+12*X+6*W**2+23*W-3

def exact(A,B):
    q,r=divmod(A,B)
    assert r.is_zero()
    return q

def main():
    u1=exact(C(specialize(u).numer),W*X*(X+1)*L9)
    v1=exact(C(specialize(v).numer),W*X*(X+1)*Mv)
    assert not u1.is_zero() and not v1.is_zero() and u1.total_degree()==v1.total_degree()==0
    F=exact(C(specialize(Dk).numer),W**2*X**2*(X+1))
    P4=exact(C(specialize(G4).numer),W*X**2*(X-1)**2*(X+1)**2*L9)
    P5=exact(C(specialize(G5).numer),W*X**3*(X+1)**3*L9)
    P6=exact(C(specialize(U06).numer),X**3*(X+1)**3*L9*Mv)
    assert [tuple(map(int,f.degrees())) for f in (F,P4,P5,P6)]==[(14,8),(14,7),(30,15),(24,18)]
    Ns=[F.resultant(A,1) for A in (P4,P5,P6)]
    degs=[int(p.degrees()[0]) for p in Ns]
    R=Ns[0].gcd(Ns[1]).gcd(Ns[2])
    q=X**2-4*X+1
    d=5*X**2-14*X+5
    C3=X**3-4*X**2+6*X-5
    G=X**2-3*X+1
    target=X*C3*d**3*G**5*(X+1)**8*(X**2-X+1)**9*(2*X-1)**13*(X-2)**14*q**38
    difference=exact(R,target)
    assert difference.total_degree()==0 and not difference.is_zero()

    xi,om=s.symbols('x w')
    fields=[]
    for fs in (G,C3):
        fsp=s.Poly(s.sympify(str(fs).replace('^','**')),xi)
        assert fsp.is_irreducible
        K0=s.QQ.alg_field_from_poly(fsp,alias='a')
        af=K0.unit
        def cv(Ft):
            y={}
            for (i,j),c in Ft.to_dict().items():
                i,j=int(i),int(j)
                y[(j,)]=y.get((j,),K0.zero)+K0.convert(int(c))*af**i
            return s.Poly.from_dict(y,om,domain=K0)
        ps=list(map(cv,(F,P4,P5,P6)))
        h=ps[0]
        for r in ps[1:]:
            h=s.gcd(h,r).monic()
        fields.append((fsp.degree(),[v.degree() for v in ps],h.degree()))
    report(degs,fields)

if __name__=="__main__":
    main()
