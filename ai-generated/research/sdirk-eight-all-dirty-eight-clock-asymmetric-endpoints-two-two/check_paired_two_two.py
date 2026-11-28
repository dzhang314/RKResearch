#!/usr/bin/env python3
"""Genuine D/S endpoints, both literal triples see both D clocks."""
from itertools import product
from sympy import QQ, Poly, symbols
from sympy.polys.fields import field
from sympy.polys.rings import ring
H,h=field('h',QQ);HR=H.ring;Z,O=H.zero,H.one
PR,t=ring('t',H)
m=1+h;a=-h;b=h
L3=lambda x:x**3-3*m*m*x/5
L4=lambda x:x**4-6*m*m*x*x/7+3*m**4/35
kap=lambda w:1+2*w-w*w
D0=lambda w:-2+w+4*w*w-w**3
C=lambda w:4*w**3-12*w*w+3*w+2
q=lambda w:-kap(w)*C(w)/D0(w)
def interp(xs,vals):
    P=PR.zero
    for i,(x,g) in enumerate(zip(xs,vals)):
        T=PR.one
        for j,y in enumerate(xs):
            if j!=i:T=T*(t-y)/(x-y)
        P+=g*T
    return P

def at(F,x):
    return sum((g*x**i for (i,),g in F.items()),Z)
def co(F,i):return F.get((i,),Z)
def strip(p,gd):
    assert p
    for x in gd:
        while p.degree()>0:
            d=p.gcd(x.numer)
            if d.degree()==0:break
            p=p.exquo(d)
    return p.monic()
def safe(gd,vals):
    for x in vals:
        assert strip(x.denom,gd).degree()==0,('unguarded rational denominator',x.denom)
def rear(role):
    # In original coordinates a=-h is the doubled physical opener of the front.
    if role=='A2':
        u=2*h; d=-3*h; ra,rd=kap(u)/2,q(u)/2
        return d,ra,rd,(u,3*u-2,D0(u)),((b,a,d),(O/2,ra,rd))
    if role=='A3':
        u=h; d=Z; ra,rd=q(u)/2,kap(u)/2
        return d,ra,rd,(u,3*u-2,D0(u)),((b,d,a),(O/2,rd,ra))
    u=2*h;d=3*h-2;ra=rd=kap(u)/2
    return d,ra,rd,(u,u-1,u-2),(((b,a,d),(O/2,ra,rd)),((b,d,a),(O/2,ra,rd)))
def front(role,d):
    u=d+h
    if role=='A2':
        s=2*d+h;gd,g=kap(u)/2,q(u)/2
        return s,g,gd,(u,3*u-2,D0(u)),(((a,d,s),(O/2,gd,g)),)
    if role=='A3':
        u=u/2;s=(d-h)/2;g,gd=kap(u)/2,q(u)/2
        return s,g,gd,(u,3*u-2,D0(u)),(((a,s,d),(O/2,g,gd)),)
    s=2-2*h-d;g=gd=kap(u)/2
    return s,g,gd,(u,u-1,u-2),(((a,d,s),(O/2,gd,g)),((a,s,d),(O/2,g,gd)))

def chart(lf,lr):
    d,ra,rd,gr,_=rear(lr)
    s,g,gd,gf,orders=front(lf,d)
    if s==b:return None
    gb=(h,m,d-a,d-b,s-a,s-d,s-b,L4(a),L4(d),g,gd,ra,rd,*gf,*gr)
    if not all(gb):return None
    J=-2*L4(a)/ra
    fA,fD=L3(a)/L4(a),L3(d)/L4(d)
    f1=(fD-fA)/(d-a);f0=fA-f1*a
    f=f0+f1*t
    D=(t-a)*(t-d)
    N,rr=divmod(L3(t)-f*L4(t),D);assert not rr
    bs=(*gb,at(N,s),at(N,b))
    if not all(bs):return None
    pr=L4(d)+J*gd*rd
    safe(bs,(*bs,pr,J,f0,f1,*N.values()))
    pp=strip(pr.numer,bs)
    A0=interp((a,d,s),(-J/2,-J*gd,-J*g))
    A1=interp((a,d,s),(-J*ra,-J*rd,L4(s)/g))
    M0=interp((s,b),(Z,2*at(N,b)))
    M1=interp((s,b),(at(N,s)/g,Z))
    def trace(A,M):
        DD=D*M+f*A
        return ((10-5*m/3)*co(DD,3)+(10-10*m/9)*co(DD,1)/m**2
          -35*((6-m)*co(A,0)+m*m*(6-5*m/3)*co(A,2))/(12*m**4))
    reads=((at(A0,b)-2*L4(b),at(A1,b)+J/2),(trace(A0,M0),trace(A1,M1)))
    safe(bs,(*A0.values(),*A1.values(),*M0.values(),*M1.values(),*(q for r in reads for q in r)))
    return pp,bs,(f0,f1,N,D),reads,(d,s,g,gd,ra,rd,J,A0,A1,M0,M1,orders)

def ext(fp):
    hh=symbols('hh');P=Poly(sum(hh**int(j)*QQ.to_sympy(c) for (j,),c in fp.items()),hh,domain=QQ)
    K=QQ.alg_field_from_poly(P);eta=K.unit
    def ev(x):
        def v(q):return sum((K.convert(c)*eta**int(i) for (i,),c in q.items()),K.zero)
        q=v(x.denom);assert q
        return v(x.numer)/q
    return K,ev

# The shared-coordinate d=0 arithmetic rear yields q odd in this branch only.
d,*_=rear('A3'); assert not d
fa=L3(a)/L4(a); f1=fa/a; f0=Z
pol=L3(t)-(f0+f1*t)*L4(t)
assert pol.compose(t,-t)==-pol and at(pol,b)==0
N,rem=divmod(pol,(t-a)*(t-d));assert not rem and not at(N,b)

cases=(('A2','A2',7,28),('A2','S',4,26),('A3','A2',10,25),
       ('A3','S',8,22),('S','A2',7,22),('S','S',4,20))
def receipts():
    for lf,lr,pd,md in cases:
        branch=chart(lf,lr);assert branch is not None
        p,guards,(f0,f1,*_),reads,_=branch
        (e0,e1),(t0,t1)=reads
        R=e0*t1-e1*t0;assert R
        safe(guards,(R,))
        assert p.degree()==pd and [(q.degree(),e) for q,e in p.factor_list()[1]]==[(pd,1)]
        if md:assert R.numer.degree()==md
        nr=R.numer.rem(p)
        assert p.gcd(nr).degree()==0 and p.gcd(f1.numer).degree()==0
        A,B,G=p.gcdex(nr)
        assert A*p+B*nr==G==1
        yield lf,lr,p,nr,R.numer

if __name__=='__main__':
    for lf,lr,p,nr,mu in receipts():
        print('phase',lf,lr,'exact pair product degree',p.degree(),
              'det numerator degree',mu.degree(),'coprime (and f1 nonzero on this factor)',flush=True)
    print('all D/S phases with each literal triple seeing both D labels excluded',flush=True)
