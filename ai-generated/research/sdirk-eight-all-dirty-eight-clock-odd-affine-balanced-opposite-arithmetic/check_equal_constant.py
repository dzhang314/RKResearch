#!/usr/bin/env python3
"""Equal-gap arithmetic/arithmetic at opposite doubled endpoints, constant M."""
from flint import fmpq as Q, fmpq_poly, fmpq_mpoly_ctx, fmpz_mod_poly_ctx
from sympy import QQ, Poly, symbols, primerange
from sympy.polys.rings import ring

C=fmpq_mpoly_ctx.get(("h","u"),ordering="lex")
h,u=C.gens()
m=1+h
cm=Q(6,7)*m*m
cc=Q(3,35)*m**4
def L4(x):
    return x**4-cm*x*x+cc
def div(p,q):
    a,r=divmod(p,q)
    assert not r
    return a
def strip(f,gs):
    assert f
    for g in gs:
        while not f.is_constant():
            d=f.gcd(g)
            if d.is_constant():
                break
            f=div(f,d)
    return f/f.leading_coefficient()
def upoly(p):
    dd=p.to_dict()
    assert all(j==0 for i,j in dd)
    return fmpq_poly([dd.get((i,0),0) for i in range(p.degrees()[0]+1)] if dd else [])
def strip_h(p,gs):
    for g in gs:
        while p.degree()>0:
            q=p.gcd(upoly(g))
            if q.degree()==0:
                break
            p,r=divmod(p,q)
            assert not r
    return p/p.leading_coefficient()
A=h*h-Q(3,5)*m*m
L=L4(h)
R=(cm-h*h)*A+L
x,y=-h+u,-h+2*u
nx,ny=x*(A*x*x-R),y*(A*y*y-R)
k=1+2*u-u*u
d=-2+u+4*u*u-u**3
c=4*u**3-12*u*u+3*u+2
F=div(d*ny+c*nx,u)
F0=2*L4(x)-2*L*k*k
F1=2*d*d*L4(y)-2*L*k*k*c*c
G0=k*(x+h*k)
G1=-k*c*(d*y-h*k*c)
hm=(h,m,A,L)
ug=(u,3*u-2,k,d,c,x,y,x-h,x+h,y-h,y+h,x+y,nx,ny)
guards=(*hm,*ug)
f=strip(F,guards)
g=strip(F0*G1-F1*G0,guards)
print("graph / affine compatibility",f.degrees(),g.degrees(),flush=True)
r=upoly(f.resultant(g,"u"))
assert r
r=strip_h(r,hm)
print("h projection",r.degree(),flush=True)
def good_place(p):
    """Exact unit certificate at one simple good place of the irreducible h factor."""
    for prime in primerange(11,500):
        Rp=fmpz_mod_poly_ctx(prime)
        tt=Rp([0,1])
        one=Rp(1)[0]
        def num(z):
            z=Q(z)
            if int(z.denominator)%prime==0:
                raise ZeroDivisionError
            return (int(z.numerator)*pow(int(z.denominator),-1,prime))%prime
        try:
            hp=Rp([num(z) for z in p])
        except ZeroDivisionError:
            continue
        if hp.degree()!=p.degree():
            continue
        for hr,mult in hp.roots():
            if mult!=1:
                continue
            hv=int(hr)
            def qf(p0):
                dic=p0.to_dict()
                if not dic:
                    return Rp(0)
                rows=[0]*(p0.degrees()[1]+1)
                for (i,j),a0 in dic.items():
                    rows[int(j)]=(rows[int(j)]+num(a0)*pow(hv,int(i),prime))%prime
                return Rp(rows)
            try:
                if not all(qf(x0)[0] for x0 in hm):
                    continue
                if qf(F).degree()!=5:
                    continue
                gq=qf(f).gcd(qf(g))
                if gq.degree()==0:
                    return prime,hv,"no common gap"
                if gq.degree()!=1:
                    continue
                u0=-gq[0]/gq[1]
                def val(p0):
                    return qf(p0)(u0)
                if not all(val(g0) for g0 in ug):
                    continue
                if not val(G0):
                    continue
                Av=val(F0)/val(G0)
                log=val(F1)-Av*val(G1)
                if log:
                    return prime,hv,int(u0),"affine inconsistent"
                L0=val(L)
                Bv=4*L0+2*hr*Av
                if not Bv or not (Bv+4*L0):
                    continue
                X,Y=val(x),val(y)
                k0,d0,c0=val(k),val(d),val(c)
                s0=one/2
                g1=k0/2
                g2=-k0*c0/(2*d0)
                K0=g1*val(A)/val(nx)
                R0=val(R)/val(A)
                assert K0
                Gt=K0*tt*(tt*tt-R0)
                assert Gt(X)==g1 and Gt(Y)==g2
                ts=(-hr,X,Y)
                gs=(s0,g1,g2)
                T=Rp(0)
                for j,(ti,gi) in enumerate(zip(ts,gs)):
                    tmp=Rp([gi])
                    for l,tj in enumerate(ts):
                        if j!=l:
                            tmp=tmp*(tt-tj)/(ti-tj)
                    T+=tmp
                JJ=T.integral()
                JJ-=JJ(-one-hr)
                qa0=JJ(ts[0])/gs[0]
                qa=qa0+(tt-ts[0])*(JJ(ts[1])/gs[1]-qa0)/(ts[1]-ts[0])
                assert qa(ts[2])*gs[2]==JJ(ts[2])
                jerr=JJ-T
                errm=(qa(-hr)-1)*(-2*L0/Bv)-jerr(-hr)
                errp=(qa(hr)-1)*(2*L0/Bv)-jerr(hr)
                if not errm or not errp:
                    continue
                pp=tt**4-val(cm)*tt*tt+val(cc)-Gt*(Av*tt+Bv*Gt)
                frontrear=(tt*tt-X*X)*(tt*tt-Y*Y)
                rest,rem=divmod(pp,frontrear)
                assert not rem and rest.degree()==2
                fourth=(qa-1)*Gt-jerr
                if rest.gcd(fourth).degree()==0:
                    return (prime,hv,int(u0),"actual fourth units",int(errm),int(errp))
            except ZeroDivisionError:
                continue
    raise AssertionError("no good place proof")

hh=symbols("h")
for p,_ in r.factor()[1]:
    if p.degree()>8:
        print("exact h factor",p.degree(),"good place",good_place(p),flush=True)
        continue
    K=QQ.alg_field_from_poly(Poly(sum(hh**i*QQ.to_sympy(QQ.convert(p[i]))
                                      for i in range(len(p))),hh,domain=QQ))
    KR,z=ring("z",K)
    eta=K.unit
    def cp(p):
        out={}
        for (i,j),c0 in p.to_dict().items():
            jj=(int(j),)
            out[jj]=out.get(jj,K.zero)+K.convert(QQ.convert(c0))*eta**int(i)
        return KR.from_dict({i:c0 for i,c0 in out.items() if c0})
    u0=cp(f).gcd(cp(g))
    assert u0
    raw=u0.degree()
    lost=[]
    for i,g0 in enumerate(ug):
        while u0.degree()>0:
            q0=u0.gcd(cp(g0))
            if q0.degree()==0:
                break
            lost.append((i,q0.degree()))
            u0=u0.exquo(q0)
    print("exact h fibre",p.degree(),"raw",raw,"retained",u0.degree(),lost,flush=True)
    assert u0.degree()==0
