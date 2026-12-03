"""Exact scalar coefficient data for the consecutive zero-sixth degeneracy."""
from sympy.polys.rings import ring

F20=(177615,-3544630,32479432,-183022642,718958959,-2116785484,
     4880997562,-9012305020,13414778044,-16109643088,15660066338,-12430967744,
     8149018184,-4454648552,2040195914,-778327664,241354337,-57876446,9899450,-1056810,52245)
R3=(-5,6,-4,1)
GOLD=(1,-3,1)

def gates(K,x,w,kind):
    R,z=ring("z",K)
    g=R.ground_new
    def I(p):
        return R.from_dict({(i+1,):a/(i+1) for (i,),a in p.items()})
    def E(p,a):
        return p.evaluate(z,a)
    def ip(aa,bb):
        res=R.zero
        for i,(a,b) in enumerate(zip(aa,bb)):
            p=g(b)
            for j,c in enumerate(aa):
                if j!=i:
                    p*= (z-g(c))/g(a-c)
            res+=p
        return res
    q=x*x-4*x+1
    m=(x-2)*(2*x-1)
    y=-x*(x+1)/q
    mu=q/(10*m)
    k=6*(x-1)**2/(5*m)
    b=-x*(x+1)/(5*m)-y
    u=(y+(1+w)*b)/(1-(1+w)*(k+mu/w))
    v=u+w*(u-y)
    d=w*(u-y)/(1+w)
    p3=z*(z-1)*(z-g(x))
    p4=p3*(z-g(y))
    p5=p4*(z-g(u))
    p6=p5*(z-g(v))
    L=I(p3)
    L5=I(p5)
    N=w*E(p4,u)-E(L,u)
    H=u-y-b-k*v
    S=mu*v*E(p4,v)/H
    Bv=-(1+w)*N*S/(u*(u-x)*(v-1)*(v-y))
    F=((1+w)*N*S+u*(u-x)*(v-1)*(v-y)*(S-E(L,v)))*H/(v*v*u*(u-x)*(v-1)*(v-y))
    clocks=(K.one,y,u,v)
    ratios=(-E(L,K.one),-E(L,y),N,Bv)
    chi=ip(clocks[:3],[-E(L5,a)/b for a,b in zip(clocks[:3],ratios[:3])])
    D=z-g(y)-(1+w)*(k*z+g(b))
    GS=(1+w)*mu*z*p4
    W=GS-D*L
    G=(D*L5+W*chi).exquo((z*p5).exquo(z-g(x)))
    if kind=="projection":
        return F,tuple(G.get((j,),K.zero) for j in (2,1,0))
    assert kind=="f20"
    assert not G
    K4=(z-g(u)-g(d))*g(N)*GS+g(d*d*(1+w)*u*(u-x))*(z-1)*W
    J6=I(p6)
    US=p6.exquo(z-g(x))
    JU=I(US)
    phi=ip(clocks,[-E(J6,a)/b for a,b in zip(clocks,ratios)])
    tau=ip(clocks,[E(JU,a)/b for a,b in zip(clocks,ratios)])
    return (K4,D*J6+W*phi,D*JU-W*tau),p6*D

def report(proj,dm,fd):
    assert proj==[0,0]
    assert dm==(5,0)
    assert fd==20
    print("Degenerate sixth quadratic: exact common linear omega factor and separate calibrated leading cases.")
    print("Off the linear factor, the actual quadratic and cubic x quotients both have constant omega gcd.")
    print("On the linear factor, degree-20 x quotient has degree-five z gcd, all forbidden; allowed degree 0.")
    print("An actual zero-diagonal sixth would require a2 nonzero and the literal distinct z=−a1/a2−v.")
