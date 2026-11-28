#!/usr/bin/env python3
"""Opposite D endpoints, mixed (2,1), degree-one M, true rear arithmetic."""
from sympy import QQ, Poly
from flint import fmpq_poly
from sympy.polys.fields import field
from sympy.polys.rings import ring

H,h=field("h",QQ)
HR=H.ring
PR,v=ring("v",H)
Z,O=H.zero,H.one
m=1+h
def L4(t):
    return t**4-t*t*(6*m*m/7)+3*m**4/35
def kap(v):
    return 1+2*v-v*v
def den(v):
    return -2+v+4*v*v-v**3
def q(v):
    return 1+4*v-4*v*v+4*v*v*(3*v-2)/den(v)
def strip(p,guards):
    if not p:
        return p
    for q in guards:
        while p.degree()>0:
            f=p.gcd(q.numer)
            if f.degree()==0:
                break
            p=p.exquo(f)
    return p.monic()
def safe(guards,terms):
    for t in terms:
        for x in PR(t).values():
            assert strip(x.denom,guards).degree()==0
def interp(xs,ys,C):
    p=[C(0)]*len(xs)
    for i,(x,z) in enumerate(zip(xs,ys)):
        r=[z]
        for j,y in enumerate(xs):
            if j==i:
                continue
            st=[C(0)]*(len(r)+1)
            iv=C(1)/(x-y)
            for k,w in enumerate(r):
                st[k]-=w*y*iv
                st[k+1]+=w*iv
            r=st
        p=[a+b for a,b in zip(p,r)]
    return p
def at(a,t,z=0):
    r=z
    for a0 in reversed(a):
        r=r*t+a0
    return r

sigma=(h*h-3*m*m/5)/L4(h)
R=6*m*m/7+1/sigma-h*h
def N(t):
    return -sigma*t*(t*t-R)
d=kap(2*h)/2
J=-2*L4(h)/d
base=(m,h,L4(h),h*h-3*m*m/5,d)
def C(v):
    return 4*v**3-12*v*v+3*v+2
assert not (q(h)*den(h)+kap(h)*C(h))

def clear(p,guards):
    p=PR(p)
    if not p:
        return []
    D=HR.one
    for q0 in p.values():
        assert strip(q0.denom,guards).degree()==0
        D=D.lcm(q0.denom)
    coeff=[HR.zero]*(p.degree()+1)
    for (i,),q0 in p.items():
        coeff[i]=q0.numer*D.exquo(q0.denom)
    return [fmpq_poly([a.get((i,),QQ.zero) for i in range(a.degree()+1)] if a else [])
            for a in coeff]
def exact_sym(p):
    return HR.from_dict({(i,):QQ.convert(p[i]) for i in range(len(p)) if p[i]})
def prem(g,f):
    c=f[-1]
    g=g.copy()
    while len(g)>=len(f):
        l=len(g)-len(f)
        b=g[-1]
        g=[c*x for x in g]
        for j,y in enumerate(f):
            g[l+j]-=b*y
        assert not g[-1]
        g.pop()
        while g and not g[-1]:
            g.pop()
    return g+[fmpq_poly()]*(len(f)-1-len(g))
def norm(g,f):
    d=len(f)-1
    cols=[prem([fmpq_poly()]*i+g,f) for i in range(d)]
    A=[[col[i] for col in cols] for i in range(d)]
    sign=1
    last=fmpq_poly([1])
    for k in range(d-1):
        pos=next((j for j in range(k,d) if A[j][k]),None)
        if pos is None:
            return HR.zero
        if k!=pos:
            A[k],A[pos]=A[pos],A[k]
            sign=-sign
        pivot=A[k][k]
        for i in range(k+1,d):
            for j in range(k+1,d):
                x,r=divmod(pivot*A[i][j]-A[i][k]*A[k][j],last)
                assert not r
                A[i][j]=x
            A[i][k]=fmpq_poly()
        last=pivot
    return exact_sym(sign*A[-1][-1])

for front_star in (False,True):
    if front_star:
        s,g,fg=2-3*h,d,(2*h-1,2*h-2)
    else:
        u=2*h
        s,g,fg=3*h,q(u)/2,(3*u-2,den(u),q(u))
    Ls=N(s)/g
    guards=(*base,*fg,s-h,s+h,Ls)
    assert all(guards)
    y1,y2=h-v,h-2*v
    N1,N2=N(y1),N(y2)
    Zlam=kap(v)*C(v)/2
    M1=(C(v)*N1+den(v)*N2).exquo(v)
    M0=(-y2*C(v)*N1-y1*den(v)*N2).exquo(v)
    assert M1.degree()==5 and M0.degree()<=5
    La=(M0+s*M1)/Ls
    A0=interp((-h,h,s),(-J/2,-J*d,-J*g),H)
    A1=interp((-h,h,s),(2*L4(h),-J/2,L4(s)/g),H)
    A=[Zlam*a+La*b for a,b in zip(A0,A1)]  # Zlam * lambda * A2
    d1=-h*h*M1+sigma*A[0]
    d3=M1+sigma*A[2]
    T=(10-5*m/3)*d3+(10-10*m/9)*d1/(m*m) \
         -35*((6-m)*A[0]+m*m*(6-5*m/3)*A[2])/(12*m**4)
    U1=C(v)*L4(y1)-at(A,y1)-J*La*kap(v)/2
    U2=den(v)**2*L4(y2)+den(v)*at(A,y2)-J*La*kap(v)*C(v)/2
    vg=(v,3*v-2,kap(v),den(v),C(v),N1,N2,*(
        y-x for y in (y1,y2) for x in (-h,h,s)),M0,M1,M0*M0-R*M1*M1,
        La,2*d*Zlam-La,2*d*La-Zlam)
    safe(guards,(*guards,Ls,M0,M1,La,*A,T,U1,U2,*vg))
    assert T and T.degree()>0
    lead=T[(T.degree(),)]
    exceptional=strip(lead.numer,guards)
    gp=(*guards,lead)
    print("front star",front_star,"trace degree",T.degree(),"leading loss",exceptional.degree(),flush=True)
    f=clear(T,gp)
    assert strip(exact_sym(f[-1]),gp).degree()==0
    ret=None
    for eq in (U1,U2):
        a=norm(clear(eq,gp),f)
        assert a,("identically zero regular norm",front_star)
        w=strip(a,gp)
        ret=w if ret is None else ret.gcd(w)
        print(" regular norm raw",a.degree(),"guarded",w.degree(),"remaining",ret.degree(),flush=True)
    assert ret is not None
    h_factors=[(name,p0) for name,F in (("leading-loss",exceptional),("regular",ret))
        for p0,_ in F.factor_list()[1]]
    for name,f in h_factors:
        K=QQ.alg_field_from_poly(Poly(f.as_expr()))
        KR,z=ring("z",K)
        eta=K.unit
        def cv(hf):
            def ev(p0):
                return sum((K.convert(c)*eta**i for (i,),c in p0.items()),K.zero)
            den0=ev(hf.denom)
            assert den0
            return ev(hf.numer)/den0
        def cp(p0):
            return KR.from_dict({(i,):cv(e) for (i,),e in PR(p0).items()})
        rows=list(map(cp,(T,U1,U2)))
        rr=KR.zero
        for r in rows:
            if r:
                rr=rr.gcd(r) if rr else r
        if not rr:
            raise AssertionError(("all specialized rows zero",front_star,name,f))
        raw=rr.degree()
        filtered=[]
        for i,g in enumerate(vg):
            while rr.degree()>0:
                a0=rr.gcd(cp(g))
                if a0.degree()==0:
                    break
                filtered.append((i,a0.degree()))
                rr=rr.exquo(a0)
        print(" exact",name,"fiber",f.degree(),"row degrees",[r.degree() for r in rows],
              "raw",raw,"retained",rr.degree(),filtered,flush=True)
        if rr.degree():
            print("RETAINED",f.as_expr(),rr,flush=True)
            raise AssertionError("needs actual fourth")
