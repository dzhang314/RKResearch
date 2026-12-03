from os import environ
from sys import argv
direct=len(argv)>1 and argv[1]=='direct'
if direct:environ["SYMPY_GROUND_TYPES"]="python"
F20=[177615,-3544630,32479432,-183022642,718958959,-2116785484,4880997562,-9012305020,13414778044,-16109643088,15660066338,-12430967744,8149018184,-4454648552,2040195914,-778327664,241354337,-57876446,9899450,-1056810,52245]
import sympy as s
from sympy.polys.rings import ring
a=s.symbols('a')
f0=s.Poly(sum(n*a**i for i,n in enumerate(F20)),a)
assert f0.is_irreducible
K=s.QQ.alg_field_from_poly(f0,alias='a')
x=K.unit
w=(7*x*x-19*x+7)/(3*(x-1)**2)
R,z=ring("z",K)
g=R.ground_new
def I(F):return R.from_dict({(j+1,):c/(j+1) for (j,),c in F.items()})
def E(f,t):return f.evaluate(z,t)
def hull(nn):
    out=R.one
    for t in nn:out*=z-g(t)
    return out
def ip(nn,vv):
    out=R.zero
    if direct:
        for j,(a,b) in enumerate(zip(nn,vv)):
            h=hull(nn[:j])
            out+=g((b-E(out,a))/E(h,a))*h
        return out
    for j,(a,b) in enumerate(zip(nn,vv)):
        h=hull(nn[:j]+nn[j+1:])
        out+=g(b/E(h,a))*h
    return out
q=x*x-4*x+1;m=(x-2)*(2*x-1)
y=-x*(x+1)/q;mu=q/(10*m); k=6*(x-1)**2/(5*m)
a0=-x*(x+1)/(5*m)-y
slope=1-(1+w)*(k+mu/w)
u=(y+(1+w)*a0)/slope
v=u+w*(u-y)
p3=hull((K.zero,K.one,x));p4=p3*(z-g(y));p5=p4*(z-g(u));p6=p5*(z-g(v))
L=I(p3);H=u-y-a0-k*v;N=w*E(p4,u)-E(L,u)
S=mu*v*E(p4,v)/H
Bv=-(1+w)*N*S/(u*(u-x)*(v-1)*(v-y))
assert Bv==S-E(L,v) and Bv!=K.zero
ss=(K.one,y,u,v);B=(-E(L,K.one),-E(L,y),N,Bv)
f=z*ip(ss,[b/a for a,b in zip(ss,B)])
P=p6.exquo(z-g(x));IP=I(P);J=I(IP);U=I(I(f));V=I(U)
def mult(p):
    Q=I(p)
    return ip(ss,[-E(Q,a)/b for a,b in zip(ss,B)])
a,b,c = map(mult,(f,z*f,z*z*f))
WP=b-z*a; WQ=-(c-2*z*b+z*z*a)/2
if direct:
    h=hull(ss)
    top=[K.zero]*4
    for i,(s,b0) in enumerate(zip(ss,B)):
        s0=E(hull(ss[:i]+ss[i+1:]),s)*b0
        top[0]+=E(IP,s)/s0
        top[1]+=E(I(f),s)/s0
        top[2]+=E(U,s)/s0-s*E(I(f),s)/(2*s0)
        top[3]+=E(I(f),s)/(2*s0)
    V0=ip(ss,[E(J,a)/b0 for a,b0 in zip(ss,B)])+g(top[0])*h
    WP=ip(ss,[E(U,a)/b0 for a,b0 in zip(ss,B)])+g(top[1])*h
    WQ=ip(ss,[E(V,a)/b0 for a,b0 in zip(ss,B)])+(g(top[2])+g(top[3])*z)*h
else:
    tau=ip(ss,[E(IP,a)/b for a,b in zip(ss,B)])
    V0=mult(p6)+(z-g(x))*tau
rr=[(J*WP-U*V0).exquo(z*z*P),(J*WQ-V*V0).exquo(z*z*P),(U*WQ-V*WP).exquo(z*z*P)]
assert [int(p.degree()) for p in rr]==[4,5,4]
if direct:
    h=rr[0]
    for u in rr[1:]:
        b=u
        while b:
            h,b=b,h.rem(b)
        h=h.monic()
    assert h==R.one
else:
    assert rr[0].gcd(rr[1]).gcd(rr[2]).monic()==R.one
print("Exact original degree-twenty field; fifth linear-factor fibre has no sixth.")
print("Three true minor polynomials have degrees 4, 5, 4 and joint gcd 1.")
print("No diagonal hypothesis at actual raw12 and no specialized z bracket was divided away.")
