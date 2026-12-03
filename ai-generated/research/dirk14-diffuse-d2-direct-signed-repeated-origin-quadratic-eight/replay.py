#!/usr/bin/env python3
from hashlib import sha256
from pathlib import Path
import runpy

D0=Path(__file__).resolve().parents[1]/"dirk14-diffuse-d2-direct-signed-repeated-origin-quadratic-seven"
B0=D0/"SHA256SUMS"
assert sha256(B0.read_bytes()).hexdigest()=="56109d7adca25495ded6ade6c90c4e53587d39ad905a8f192e8e4a9d5985cc3e"
for line in B0.read_text().splitlines():
    h,f=line.split(maxsplit=1)
    assert sha256((D0/f).read_bytes()).hexdigest()==h
P0=runpy.run_path(str(D0/"replay.py"))
for k in ("S","Q","Y","X","poly","prim","pfit","hull","val","dot","integ","head","power_row"):
    globals()[k]=P0[k]

def eight(v,H0):
    ys,A,g,lam,Pn,marks=H0
    t=ys[6]
    gamma=1/(6*(1-v))
    R=gamma*Y*(Y-v)
    Dt=g[6]-val(R,t)
    F=hull(ys[:5])
    f1,f2=F,Y*F
    def C(f):
        c=S.Poly(f,Y)
        return sum(c.nth(j)*p for j,p in enumerate(Pn))
    shapes=[]
    for f in (f1,f2):
        f0=val(f,t)/(20*t*Dt)
        aa=poly(f0*Y**3+v*C(f))
        bb=poly(Y*(Y-t)*f/5-(Y-v)*(prim(f)+f0*gamma*Y**4))
        shapes.append((aa,bb))
    aa,bb=shapes
    res=poly(aa[0]*bb[1]-aa[1]*bb[0])
    return shapes,res


def actual_eighth(v,H0):
    ys,A,g,lam,Pn,marks=H0
    t=ys[6]
    R=Y*(Y-v)/(6*(1-v))
    Dt=g[6]-val(R,t)
    F=hull(ys[:5])
    shapes,raw=eight(v,H0)
    q,rr=S.div(raw,Y**2*F*(Y-t),Y)
    q=S.Poly(q,Y).monic().as_expr()
    assert rr==0 and S.degree(q,Y)==4 and S.Poly(q,Y).is_irreducible
    def red(f):
        return S.rem(f,q,Y)
    def div(f,g):
        assert S.gcd(g,q,Y)==1
        return red(f*S.invert(g,q,Y))
    (A5,B5),(A6,B6)=shapes
    assert all(S.gcd(p,q,Y)==1 for p in (A5,lam,Y,Y-t,F))
    gh=div(-B5,A5)
    delta=red(gh-R)
    d=div(Y*(Y-t),5*(Y-v))
    a7=div(Y**3*delta,20*t*(Y-v)*Dt)
    a6=div(div(prim(R),R)*delta-d*delta-a7*Dt,g[5])
    assert all(S.gcd(p,q,Y)==1 for p in (gh,delta,d,a6,a7))
    h=div(gh,lam)
    W=power_row
    inp=[red(Y**(j+1)/(j+1)+h*Pn[j]-a7*t**j-d*Y**j)for j in range(5)]
    row=[red(w)for w in W(ys[:5],inp)]
    row[0]-=a6
    row=[*row,a6,a7,d]
    assert all(red(p)==p for p in row)
    for j,p in enumerate(Pn):
        u=dot(row[:7],[y**j for y in ys])+d*Y**j
        assert red(u-Y**(j+1)/(j+1)-h*p)==0
    for j,p in enumerate(marks):
        u=dot(row[:7],[z*y**j for y,z in zip(ys,g)])+d*gh*Y**j
        assert red(u-h*p)==0
    return q,gh,row

def cert8():
    from flint import arb, arb_poly, ctx
    ctx.dps=185
    def ab(p):
        n,d=S.fraction(p)
        return arb(int(n))/int(d)
    def poly0(p,s):
        return arb_poly([ab(c)for c in reversed(S.Poly(p,s).all_coeffs())])
    def at(p,y,s=Y):
        return poly0(p,s)(y)
    def nz(x):
        assert x>0 or x<0
        return x
    def z(x):
        assert x.contains(0)
    def sign(x):
        nz(x)
        return 1 if x>0 else -1
    def rbox(r,s):
        return ab(r).union(ab(s))
    def cut(poly_,lo,hi,j=65):
        lo,hi=Q(lo),Q(hi)
        bb=rbox(lo,hi)
        for f in (poly_.derivative(),):
            nz(f(bb))
        s0=sign(poly_(ab(lo)))
        assert s0!=sign(poly_(ab(hi)))
        while hi-lo>Q(1,10**j):
            md=(lo+hi)/2
            if sign(poly_(ab(md)))==s0:
                lo=md
            else:
                hi=md
        return rbox(lo,hi)
    v=Q(1,4)
    H0=head(v,Q(6,5))
    ys,A,g,lam,Pn,marks=H0
    q,gh,ah=actual_eighth(v,H0)
    y=cut(poly0(q,Y),".28893",".28894",100)
    g8=at(gh,y)
    yn=[*[ab(p)for p in ys],y]
    gg=[*[ab(p)for p in g],g8]
    ss=[*[ab(ys[i])for i in (1,2,3,4,6)],y]
    gs=[*[ab(g[i])for i in (1,2,3,4,6)],g8]
    dN=[nz(Sprod(s-t for j,t in enumerate(ss)if j!=i))for i,s in enumerate(ss)]
    u=[(1-s/ab(v))/(nz(g0)*d0)for s,g0,d0 in zip(ss,gs,dN)]
    JJ=[S.Poly(S.jacobi(j,1,1,2*X-1),X).monic().as_expr()for j in range(7)]
    assert all(integ(X*(1-X)*p*X**j)==0 for i,p in enumerate(JJ) for j in range(i))
    nn=[integ(X*(1-X)*p**2)for p in JJ]
    assert all(p>0 for p in nn)
    J=[poly0(p,X)for p in JJ]
    slope=[J[6][j]*dot(u,[p**j for p in ss])for j in range(7)]
    psi=arb_poly(slope)
    nz(psi[6])
    eta=cut(psi,".59908",".59909",75)
    xh=[eta*s for s in ss]
    coeff=[dot(u,[p(x)for x in xh])/ab(n)for p,n in zip(J,nn)][:6]
    D=sum((c*p for c,p in zip(coeff,J)),arb_poly())
    dc=nz(D[5])
    v5=D*(1/dc);K=-eta**5/dc
    tails=[cut(v5,a,b,50)for a,b in (
        (".08979",".08982"),(".33618",".33622"),(".55812",".55816"),
        (".76876",".76881"),(".92675",".92680"))]
    b=tails[3]
    phys=[arb(0),arb(1),*xh,*tails]
    assert len(phys)==13
    assert all(0<x<1 for x in phys[2:])
    for i,x in enumerate(phys):
        for z0 in phys[:i]:
            assert abs(x-z0)>arb(".04")
        assert abs(1-x/(eta*ab(v)))>arb(".15")
    Om=prod_poly(phys)
    G=prod_poly(xh)
    OX=arb_poly([0,-1,1])*G*v5
    for i in range(14):
        z(Om[i]-OX[i])
    def integ0(p,r=0):
        return sum((p[j]/(j+1+r)for j in range(len(p))),arb(0))
    z(integ0(Om))
    dOmega=Om.derivative()
    ii=arb_poly([sum((Om[k]/(k-j)for k in range(j+1,14)),arb(0))for j in range(13)])
    ww=[nz(ii(x))/nz(dOmega(x))for x in phys]
    H=[K/nz(dOmega(x)) if i not in (1,11) else arb(0)for i,x in enumerate(phys)]
    # b is the fourth quintic root. Both old weighted sites have H=0.
    assert phys[11] is b
    wh=[ww[0]-H[0]/gg[5],*ww[2:6],H[0]/gg[5],*ww[6:8]]
    assert len(wh)==8 and all(abs(w)>arb(".0004")for w in wh)
    assert all(abs(w)>arb(".0004")for w in ww[1:])
    for i,j in zip(range(2,8),(1,2,3,4,6,7)):
        z(ii(phys[i])*gg[j]-K*(1-yn[j]/ab(v)))
    for k in range(14):
        z(dot(ww,[p**k for p in phys])-arb(1)/(k+1))
    for k in range(10):
        z(dot(H,[(x-1)*(x-b)*x**k for x in phys]))
    f=-integ0(Om,1)
    nz(f)
    z(dot(ww,[x**14 for x in phys])-arb(1)/15-f)
    print("Exact eighth quartic root in (.28893,.28894) and scale sextic root in (.59908,.59909).")
    print("13 scalar labels in [0,1], gaps > .04; both physical origin shares and all individual weights > .0004 in magnitude.")
    print("Original 14 scalar moments and 10 B2-mark moments; scalar order-15 defect sign:",sign(f))
    aa=[*[ [ab(c) for c in p] for p in A], [at(p,y)for p in ah]]
    assert aa[5][5]==0 and all(abs(a0)>arb(".00001")for a0 in aa[7][-3:])
    Hh=[w*g0/(1-q0/ab(v))for w,g0,q0 in zip(wh,gg,yn)]
    orig=[H[0],*H[2:6],H[0],*H[6:8]]
    assert Hh[0]==0 and all(abs(p)>arb("1e-5")for p in Hh[1:])
    for j in range(1,8):
        z(Hh[j]-orig[j])
    n=0
    for i,(xi,hi) in enumerate(zip(yn,Hh)):
        m=[eta*wh[i]*c/nz(wh[j])for j,c in enumerate(aa[i])]
        for j,p in enumerate(Pn):
            ee=dot(m,[w*x**j for w,x in zip(wh,yn)])-eta*(wh[i]*xi**(j+1)/(j+1)+hi*at(p,xi))
            z(ee);n+=1
        for j,p in enumerate(marks):
            ee=dot(m,[w*c*x**j for w,c,x in zip(wh,gg,yn)])-eta*hi*at(p,xi)
            z(ee);n+=1
    assert n==80
    print("All 80 original signed raw comparisons pass, including degree-six scalar on the eighth.")
    print("No projected high closure, old orientation, forward restoration, or upper bound.")

def Sprod(values):
    x=1
    for v in values:x*=v
    return x
def prod_poly(xx):
    from flint import arb_poly
    return Sprod(arb_poly([-a,1])for a in xx)

if __name__=="__main__":
    cert8()
