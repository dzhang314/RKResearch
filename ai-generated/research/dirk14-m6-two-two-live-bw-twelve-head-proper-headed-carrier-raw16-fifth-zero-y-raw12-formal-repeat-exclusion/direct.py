"""Independent exact primitive and Python signed-subresultant construction."""
from os import environ
environ["SYMPY_GROUND_TYPES"]="python"
from math import lcm
import sympy as s
from sympy.polys.fields import field
from sympy.polys.rings import ring
from constants import report,GCD_EXP

def main():
    K,x,w=field("x w",s.QQ)
    Q,Z=ring("Z",K)
    g=Q.ground_new
    def I(p):
        return Q.from_dict({(j+1,):c/(j+1) for (j,),c in p.items()})
    def ev(p,z):
        return p.evaluate(Z,z)
    q=x*x-4*x+1
    y=-x*(x+1)/q
    m=(x-2)*(2*x-1)
    k=6*(x-1)**2/(5*m)
    b0=-x*(x+1)/(5*m)-y
    mu=q/(10*m)
    slope=1-(1+w)*(k+mu/w)
    u=(y+(1+w)*b0)/slope
    v=u+w*(u-y)
    d=w*(u-y)/(1+w)
    p3=Z*(Z-1)*(Z-g(x))
    p4=p3*(Z-g(y))
    p5=p4*(Z-g(u))
    p6=p5*(Z-g(v))
    L=I(p3)
    Ip6=I(p6)
    N=w*ev(p4,u)-ev(L,u)
    H=u-y-b0-k*v
    Sv=mu*v*ev(p4,v)/H
    Bv=-d*w*(u-y)*Sv*N/(d*d*u*(u-x)*(v-1)*(v-y))
    F0=(1+w)*N*Sv+u*(u-x)*(v-1)*(v-y)*(Sv-ev(L,v))
    Fd=F0*H/(v*v*u*(u-x)*(v-1)*(v-y))

    R,ww,xx=ring("w x",s.ZZ)
    def P(f):
        p=f.numer
        d=lcm(*(int(c.denominator) for c in p.values()))
        return R.from_dict({(j,i):int(c*d) for (i,j),c in p.items()})
    F=P(Fd).exquo(ww**2*xx**2*(xx+1))
    assert tuple(reversed(F.degrees()))==(14,8)
    guards=xx*(xx-1)*(xx+1)*(xx-2)*(2*xx-1)*ww*(ww+1)*(xx**2-4*xx+1)*(5*xx**2-14*xx+5)
    pts=(K.zero,K.one,x,y,u,v)
    for i,a in enumerate(pts):
        for b in pts[:i]:
            guards*=P(a-b)
    for q in (N,Bv,H,slope):
        guards*=P(q)
    def sat(p):
        assert p
        while True:
            z=p.gcd(guards)
            if z.degrees()==(0,0):
                return p
            p=p.exquo(z)
    nodes=(K.one,y,u,v)
    vals=(-ev(L,K.one),-ev(L,y),N,Bv)
    z0,x0=s.symbols("omega a")
    gf=s.Poly(x0*x0-3*x0+1,x0,domain=s.QQ)
    assert gf.is_irreducible
    K0=s.QQ.alg_field_from_poly(gf,alias='a')
    A0=K0.unit
    def cv(p):
        data={}
        for (i,j),v in p.items():
            data[(i,)]=data.get((i,),K0.zero)+K0.convert(v)*A0**j
        return s.Poly.from_dict(data,z0,domain=K0)
    rows=[]
    for k,A in enumerate(nodes):
        others=[j for j in range(4) if j!=k]
        cs=[]
        for j in others:
            p=Z*(Z-g(A))
            for i in others:
                if i!=j:
                    p*=Z-g(nodes[i])
            # Compute each signed Jacobi read by integrating the actual anchored input.
            cs.append(-vals[j]*ev(I(p),A)/(nodes[j]*A**3))
        gs=list(map(sat,(P(ev(Ip6,A)),P(cs[0]-cs[1]),P(cs[0]-cs[2]))))
        ns=[F.resultant(v) for v in gs]
        a=ns[0].ring.gens[0]
        pp=ns[0].ring.one
        for g0,k0 in zip((a,a+1,a-2,2*a-1,a*a-a+1,a*a-4*a+1,a*a-3*a+1),GCD_EXP[k]):
            pp*=g0**k0
        assert ns[0].gcd(ns[1]).gcd(ns[2]).exquo(pp).degree()==0
        gg=cv(F)
        for v0 in gs:
            gg=s.gcd(gg,cv(v0)).monic()
        rows.append(([tuple(reversed(v.degrees())) for v in gs],[v.degree() for v in ns],gg.degree()))
    report(rows)

if __name__=="__main__":
    main()
