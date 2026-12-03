"""Exact affine charge determinant using scalar chronological formulas."""
import sympy as s
from sympy.polys.fields import field
from common import report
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

def interp(values,nodes,t):
    z=K.zero
    for i,(v,s0) in enumerate(zip(values,nodes)):
        a=v
        for j,q0 in enumerate(nodes):
            if i!=j:
                a*=(t-q0)/(s0-q0)
        z+=a
    return z

def main():
    ax=alpha(x)
    delta=w*(u-y)/(1+w)
    chi=interp([J5(K.one)/E,J5(y)/Y,-J5(u)/N],[K.one,y,u],x)
    j5=J5(x)/L(x)
    c1=1/((v-u)*(v-y))
    sig=mu*v*(v-y)/DD
    h0=x-y-(1+w)*ax
    h1=(w*(v-y)-sig)*c1
    ell0=(x-u-delta-h0)*ax
    ell1=(-delta*w*(v-y)-(u-y)*sig)*c1-h1*ax
    C=delta**2*u*(u-x)*(x-1)*(x-y)/N
    E0=ell0+ell1*chi+C
    E1=ell0+ell1*j5
    D0=h0+v-x+h1*chi
    D1=h0+v-x+h1*j5
    # Keep both affine rows undivided at every specialized coefficient.
    P=specialize(E0*D1-E1*D0).numer
    U=specialize(u-x).numer
    Y0=specialize(u-y).numer
    V=specialize(v-x).numer
    X,W=Ka.gens[0].numer,Ka.gens[1].numer
    H1=P*X**2*(X+1)**2*(W+1)**2
    H2=(X-1)**4*U*Y0**2*V**2
    assert H1 and H2 and H1.exquo(H2).degrees()==(0,0)
    report(P.degrees())

if __name__=="__main__":
    main()
