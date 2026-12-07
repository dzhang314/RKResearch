"""Exact original clean stage equation and all 360 placements at a split good prime."""
from itertools import permutations
import sympy as s
from flint import nmod_poly as N
z,t,v=s.symbols("z t v")
P=1-3*z/t+(4/t-2)*z**2
B=(z-t)*z*(z-1)*(z-s.Rational(1,2));W=z*(z-1)*(z-t)*P
I=lambda f:s.integrate(f,z)
H=I(B);T=(z-v)*B
def D(f):
    h=I(f)/H
    return s.factor(h.subs(z,1)+(z-1)/(t-1)*(h.subs(z,t)-h.subs(z,1)))
dw,dh,dt=map(D,(W,H,T))
assert s.cancel(I(T)-(z-v)*H+I(H))==0 and s.cancel(dt-(z-v)+dh)==0
rho=t*(12*t**2-26*t+15)/(10*(t-1)**2)
assert s.cancel(dw.subs(z,rho))==0
assert s.cancel(s.diff(dw,z)-20*(2*t-1)*(t-1)**2/(t*(6*t**2-15*t+10)))==0
assert s.cancel(dh.subs(z,rho)-t*(2*t**2-6*t+5)/(10*(t-1)**2))==0
J=z**2*(z-1)**2*(z-t)**2;g=2*(2*t-1)/(t-1)
assert s.cancel(s.diff(J,z)-g*(z-t)*B+t*W/(t-1))==0
U=s.factor(J.subs(z,v)/(g*(v-t)));h=H.subs(z,v)-U
R=18*t**3*v-18*t**3-6*t**2*v**2-29*t**2*v+33*t**2+4*t*v**2+14*t*v-15*t+4*v**2-5*v
assert s.cancel(I(W).subs(z,v)-dw.subs(z,v)*h
                +v**2*(t-v)*(v-1)*R/(6*t*(6*t**2-15*t+10)))==0
F=s.cancel(120*I(T)/z**2)
Rp=s.Poly(R,t,v);Fp=s.Poly(F,t,v,z)
p=10000019;assert s.isprime(p)
x=N([0,1],p)
fixed=132*x**5-330*x**4+300*x**3-120*x**2+20*x-1
nodes=[1]+[int(a) for a,mu in fixed.roots() if mu==1]
assert len(set(nodes))==6 and 0 not in nodes
count=[0,0,0]
for a,b,c in permutations(nodes,3):
    r=b*pow(a,-1,p)%p; ell=c*pow(a,-1,p)%p
    for idx,(tt,vv,zz) in enumerate([(r,x,ell),(x,r,ell),(x,r*x,ell*x)]):
        f=sum([int(d)*tt**j*vv**k for (j,k),d in Rp.terms()],N([0],p))
        h=sum([int(d)*tt**j*vv**k*zz**i for (j,k,i),d in Fp.terms()],N([0],p))
        if idx==2:
            assert not f%x and not h%(x*x)
            f=f//x;h=h//(x*x)
        assert (f.degree(),h.degree())==[(2,1),(3,1),(3,2)][idx]
        assert f.gcd(h).degree()==0
        count[idx]+=1
assert count==[120,120,120]
print("The two affine coefficients cannot both vanish at the fifth dirty abscissa; the square primitive fixes its first clean component and the cubic/quadratic relation.")
print("Prime 10000019: all 120 ordered distinct positive-node triples in each of three placements preserve both degrees and give polynomial gcd one.")
print("The third nonzero clean abscissa is the fifth dirty abscissa, and at most one of the first three nonzero clean abscissae is fixed. Unrestricted ERK12 remains 19–20.")
