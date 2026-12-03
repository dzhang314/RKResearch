"""Independent literal triangular matrix replay and integer-ring subresultant backend."""
from os import environ
environ["SYMPY_GROUND_TYPES"]="python"
from math import lcm
import sympy as s
from sympy.polys.fields import field
from sympy.polys.rings import ring
from constants import report

def main():
    K,x,w=field("x w",s.QQ)
    Q,Z=ring("Z",K)
    g=Q.ground_new
    def I(p):
        return Q.from_dict({(i+1,):c/(i+1) for (i,),c in p.items()})
    def ev(p,t):
        return p.evaluate(Z,t)
    def zero_at(values,nodes):
        z=K.zero
        for i,(v,s0) in enumerate(zip(values,nodes)):
            a=v
            for j,q0 in enumerate(nodes):
                if i!=j:
                    a*=-q0/(s0-q0)
            z+=a
        return z

    q=x*x-4*x+1
    m=(x-2)*(2*x-1)
    y=-x*(x+1)/q
    k=6*(x-1)**2/(5*m)
    phi0=-x*(x+1)/(5*m)
    a=phi0-y
    mu=q/(10*m)
    u=(y+(1+w)*a)/(1-(1+w)*(k+mu/w))
    v=u+w*(u-y)
    delta=w*(u-y)/(1+w)
    assert delta==(a+k*u)*w+mu*u
    p3=Z*(Z-1)*(Z-g(x))
    p4=p3*(Z-g(y))
    p5=p4*(Z-g(u))
    p6=p5*(Z-g(v))
    L,L5,L6=map(I,(p3,p5,p6))
    D=u-y-(a+k*v)
    N=w*ev(p4,u)-ev(L,u)
    S3=mu*v*ev(p4,v)/D
    # From the literal fifth fourth commutator, not an extrapolated fifth weight.
    Bv=-delta*w*(u-y)*S3*N/(delta**2*u*(u-x)*(v-1)*(v-y))
    E=-ev(L,K.one)
    Y=-ev(L,y)
    chi=zero_at([-ev(L5,s0)/b for s0,b in zip((K.one,y,u),(E,Y,N))],(K.one,y,u))
    ups=zero_at([-ev(L6,s0)/b for s0,b in zip((K.one,y,u,v),(E,Y,N,Bv))],(K.one,y,u,v))
    ca=chi/((v-u)*(v-y))
    ba=(a-(v-y)*ca)/(u-y)
    aa=1-ba-ca

    pv=[ev(p3,s0) for s0 in (y,u,v)]
    z=(y,u,v,K.zero)
    T=[[0,0,0,0],
       [(w*ev(p4,u)-delta*pv[1])/pv[0],delta,0,0],
       [0,S3/pv[1],0,0],
       [aa/pv[0],ba/pv[1],ca/pv[2],0]]
    def mv(M,v):
        return [sum(c*u for c,u in zip(r,v)) for r in M]
    def cmt(f):
        v=[ev(f,s0) for s0 in z[:3]]+[K.zero]
        v1=mv(T,v)
        v2=mv(T,[a*b for a,b in zip(z,v)])
        v3=mv(T,v1)
        return [a*b-c-d for a,b,c,d in zip(z,v1,v2,v3)]
    eta=cmt(p3)[-1]
    T[3][3]=eta
    assert cmt(p3)[-1]==0
    M4=cmt(p4)
    r4=M4[-1]+delta**2*u*(u-x)*y/N
    r5=cmt(p5)[-1]
    assert r5==(-v-eta)*chi
    F0=M4[2]+delta**2*u*(u-x)*(v-1)*(v-y)*(S3-ev(L,v))/N
    Fd=F0*N*D/(delta**2*v*v*u*(u-x)*(v-1)*(v-y))

    R,ww,xx=ring("w x",s.ZZ)
    def P(f):
        p=f.numer
        d=lcm(*(int(c.denominator) for c in p.values()))
        return R.from_dict({(j,i):int(c*d) for (i,j),c in p.items()})
    l9=9*xx**2*ww-xx**2-21*xx*ww+4*xx+9*ww-1
    mv=6*xx**2*ww**2+23*xx**2*ww-3*xx**2-18*xx*ww**2-56*xx*ww+12*xx+6*ww**2+23*ww-3
    assert P(u).exquo(ww*xx*(xx+1)*l9).degrees()==(0,0)
    assert P(v).exquo(ww*xx*(xx+1)*mv).degrees()==(0,0)
    F=P(Fd).exquo(ww**2*xx**2*(xx+1))
    V=P(r4).exquo(ww*xx**2*(xx-1)**2*(xx+1)**2*l9)
    W=P(r5).exquo(ww*xx**3*(xx+1)**3*l9)
    B=P(ups).exquo(xx**3*(xx+1)**3*l9*mv)
    assert [tuple(reversed(f.degrees())) for f in (F,V,W,B)]==[(14,8),(14,7),(30,15),(24,18)]
    # Compute the product resultant by two independent signed-subresultant runs.
    W0=P(chi).exquo(xx**2*(xx+1)**2*l9)
    W1=P(eta+v).exquo(ww*xx*(xx+1))
    assert (W0*W1).primitive()[1] in (W.primitive()[1],-W.primitive()[1])
    N4=F.resultant(V)
    N5=F.resultant(W0)*F.resultant(W1)
    N6=F.resultant(B)
    degs=[f.degree() for f in (N4,N5,N6)]
    ax=N4.ring.gens[0]
    c3=ax**3-4*ax**2+6*ax-5
    gold=ax**2-3*ax+1
    tgt=ax*c3*(5*ax**2-14*ax+5)**3*gold**5*(ax+1)**8*(
        ax**2-ax+1)**9*(2*ax-1)**13*(ax-2)**14*(ax**2-4*ax+1)**38
    rr=N4.gcd(N5).gcd(N6)
    assert rr.exquo(tgt).degree()==0
    fields=[]
    z0=s.symbols("omega")
    ax0=s.symbols("x")
    for f in (gold,c3):
        fp=s.Poly(f.as_expr(),ax0,domain=s.QQ)
        assert fp.is_irreducible
        K0=s.QQ.alg_field_from_poly(fp,alias="b")
        A0=K0.unit
        def cv(r):
            p={}
            for (i,j),c in r.items():
                p[(i,)]=p.get((i,),K0.zero)+K0.convert(c)*A0**j
            return s.Poly.from_dict(p,z0,domain=K0)
        polys=list(map(cv,(F,V,W,B)))
        h=polys[0]
        for p in polys[1:]:
            h=s.gcd(h,p).monic()
        fields.append((fp.degree(),[p.degree() for p in polys],h.degree()))
    report(degs,fields)

if __name__=="__main__":
    main()
