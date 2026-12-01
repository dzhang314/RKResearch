#!/usr/bin/env python3
"""Literal chronological vs closed-polynomial Fraction checks, no unknown primes."""
from fractions import Fraction as Q
from itertools import product
from functools import lru_cache
from math import comb
from sys import argv

def vec(*a): return tuple(map(Q,a))
def trim(c):
    a=list(c)
    while len(a)>1 and not a[-1]: a.pop()
    return tuple(a)
def scale(a,c): return trim(c*x for x in a)
def add(*ps): return trim(sum((p[i] for p in ps if i<len(p)),Q(0)) for i in range(max(map(len,ps))))
def mul(a,b):
    c=[Q(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): c[i+j]+=x*y
    return trim(c)
def ev(a,x):
    r=Q(0)
    for z in a[::-1]: r=r*x+z
    return r
def roots(*xs):
    r=vec(1)
    for x in xs: r=mul(r,vec(-x,1))
    return r
def intat(p,x): return sum((a*x**(j+1)/(j+1) for j,a in enumerate(p)),Q(0))
def lin(A,b):
    C=[[Q(x) for x in r]+[Q(v)] for r,v in zip(A,b)]
    n=len(C)
    for i in range(n):
        k=next(j for j in range(i,n) if C[j][i])
        C[k],C[i]=C[i],C[k]
        z=C[i][i]
        C[i]=[c/z for c in C[i]]
        for j in range(n):
            if j==i: continue
            z=C[j][i]
            C[j]=[a-z*b for a,b in zip(C[j],C[i])]
    return tuple(r[-1] for r in C)
@lru_cache(maxsize=256)
def cards(nodes):
    out=[]
    for x in nodes:
        f=roots(*(z for z in nodes if z!=x))
        out.append(scale(f,1/ev(f,x)))
    return tuple(out)
def interp(nodes,values,direct):
    if not direct: return trim(lin([[x**j for j in range(len(nodes))] for x in nodes],values))
    p=vec(0)
    for f,y in zip(cards(nodes),values):
        p=add(p,scale(f,y))
    return p
def divroot(p,x):
    q=[Q(0)]*(len(p)-1)
    for i in range(len(q)-1,-1,-1):
        q[i]=p[i+1]+x*(q[i+1] if i+1<len(q) else 0)
    assert p[0]+x*q[0]==0
    assert mul(trim(q),vec(-x,1))==p
    return trim(q)
def polydeg(p): return len(p)-1
def exact_mom(taps,nodes,x,j):
    return sum((a*c**j for a,c in zip(taps,nodes)),Q(0))==x**(j+1)/(j+1)
def from_moms(nodes,x,res=None):
    rhs=[x**(j+1)/(j+1) for j in range(1,len(nodes)+1)]
    if res:
        a,c=res
        rhs=[y-a*c**j for j,y in enumerate(rhs,1)]
    return lin([[c**j for c in nodes] for j in range(1,len(nodes)+1)],rhs)
def taps_card(nodes,x,res=None):
    # Integrate the positive-degree interpolation cardinals c*L_i(c)/node_i.
    out=[]
    for c in nodes:
        f=roots(0,*(r for r in nodes if r!=c))
        val=intat(f,x)
        if res:
            a,b=res
            val-=a*ev(f,b)
        out.append(val/ev(f,c))
    return tuple(out)
def weighted(taps,sites,k): return sum((a*c**k for a,c in zip(taps,sites)),Q(0))

def phi_closed(Y,v,z): return Y**4/4-(v+z)*Y**3/3+v*z*Y**2/2
def psi_closed(th,ze,x): return th*(th-2*th)*(th-ze)*(th-x)
def T_closed(th,ze,x): return -x**3*(3*x*x-5*(2*th+ze)*x+20*th*ze)/60
def B_closed(th,x): return x**3*(3*x*x-15*th*x+20*th*th)/60
def H_closed(th,x): return th**4*(15*x-7*th)/60

def first_two(th,sig,ze,direct):
    xi=2*th
    at4=taps_card((th,xi),xi) if direct else from_moms((th,xi),xi)
    at5=taps_card((th,xi,ze),ze) if direct else from_moms((th,xi,ze),ze)
    nn4=(Q(0),sig,th,xi)
    nn5=(Q(0),sig,th,xi,ze)
    rr4=(xi-sum(at4),Q(0),*at4); rr5=(ze-sum(at5),Q(0),*at5)
    assert all(exact_mom(rr4,nn4,xi,j) and exact_mom(rr5,nn5,ze,j) for j in range(4))
    a=(rr4[2],rr5[2]); b=(weighted(rr4,nn4,4)-xi**5/5,weighted(rr5,nn5,4)-ze**5/5)
    assert a==(2*xi/3,ze**3*(4*th-ze)/(12*th**2*(ze-th)))
    assert b==(B_closed(th,xi),B_closed(th,ze))
    assert a[0]*b[1]-b[0]*a[1]==th*ze**3*(ze-xi)**3/(15*(ze-th))
    return a,b

def return_check(th,sig,ze,k,di,direct):
    # Distinct physical raw3 and raw6 theta amplitudes are retained; the
    # same-clock distribution between their taps need not be specialized.
    xi=2*th
    urel=1-k
    a32=th**3/(6*sig*(th-sig))
    d3=th*(2*th-3*sig)/(6*(th-sig))
    raw3=(th-a32-d3,a32,d3)
    R=(Q(0),sig,th,xi,ze,th)
    if direct:
        a65=th**4*k/(4*ze*(ze-th)*(ze-xi))
        a64=(-k*th**3/6-a65*ze*(ze-th))/(xi*(xi-th))
    else:
        i3=intat(roots(0,sig,th),th)
        a64,a65=lin([[x*(x-th) for x in (xi,ze)],
                    [x*(x-sig)*(x-th) for x in (xi,ze)]],
                    [-k*th**3/6,k*i3])
    a62=urel*a32
    a63=(th*th/2-a62*sig-a64*xi-a65*ze)/th-di
    rr=(th-sum((a62,a63,a64,a65,di)),a62,a63,a64,a65,di)
    assert all(exact_mom(rr,R,th,j) for j in range(3))
    poly=roots(0,sig,th)
    assert sum((a*ev(poly,c) for a,c in zip(rr,R)),Q(0))==k*intat(poly,th)
    b3=weighted(raw3,R[:3],4)-th**5/5
    b6=weighted(rr,R,4)-th**5/5
    target=(b6-urel*b3)/k
    assert target==H_closed(th,ze)
    assert target==-T_closed(th,ze,th)
    return target

direct=argv[1]=='direct'
D=vec(1,-27,225,-825,1485,-1287,429)
leg=[Q((-1)**(7-j)*comb(7,j)*comb(7+j,j)) for j in range(8)]
assert tuple(j*leg[j]/56 for j in range(1,8))==D
tail=[]
for v,z in product(map(Q,('-2','-1/3','1/9','1/3','1','3/2')),
                   map(Q,('-3/2','-2/3','1/5','2/5','1','2','3'))):
    h=v*v+z*z-4*v*z
    if not h or v==z: continue
    t=-v*z*(v+z)/h
    nodes=tuple(1-x for x in (v,z,t))
    if not t or len(set(nodes))!=3 or not all(ev(D,x) for x in nodes): continue
    vals=tuple(phi_closed(x,v,z) if direct else intat(roots(0,v,z),x) for x in (v,z,t))
    assert vals==tuple(intat(roots(0,v,z),x) for x in (v,z,t))
    if not all(vals): continue
    P=interp(nodes,tuple(ev(D,x)/y for x,y in zip(nodes,vals)),direct)
    assert P!=vec(0) and polydeg(P)<=2
    assert all(-ev(D,x)/ev(P,x)==-y for x,y in zip(nodes,vals))
    tail.append((v,z,t,P))
assert any(1 in (v,z,t) for v,z,t,P in tail)

profiles=sextics=raw6=returned=cross_num=denom_drop=0
for v,z,t,P in tail+[(Q(0),Q(0),Q(0),vec(1)),(Q(0),Q(0),Q(0),vec(0,1))]:
    for th in map(Q,('-2/3','-1/4','1/7','1/4','2/5','1/2','2')):
        xi=2*th
        if any(y==1-th or y==1-xi for y in (v,z,t)): continue
        if not all(ev(D,x)*ev(P,x) for x in (th,xi)): continue
        R=lambda x: ev(P,x)/ev(D,x)
        B=vec(0,0,0,th**2/3,-th/4,Q(1,20))
        H=vec(-7*th**5/60,th**4/4)
        samples=tuple(map(Q,range(-4,5)))
        Nsamp=lambda x: (x-th)*B_closed(th,xi)*R(xi)*ev(D,x) - th*B_closed(th,x)*ev(P,x) - (x-xi)*H_closed(th,x)*R(th)*ev(D,x)
        if direct:
            N=interp(samples,tuple(Nsamp(x) for x in samples),True)
        else:
            N=add(scale(mul(vec(-th,1),D),B_closed(th,xi)*R(xi)),scale(mul(B,P),-th),scale(mul(mul(vec(-xi,1),H),D),-R(th)))
        assert all(ev(N,x)==Nsamp(x) for x in samples+(th,xi))
        Nred=divroot(divroot(N,th),xi)
        assert polydeg(Nred)==6 and Nred[-1]==-429*th**4*R(th)/4
        sextics+=1
        if polydeg(P)<2: denom_drop+=1
        for ze in (Q(-2),Q(-1,4),Q(1,10),Q(1,2),Q(2,3),4*th):
            if ze in {0,th,xi,1-v,1-z,1-t} or not ev(P,ze)*ev(D,ze): continue
            for sig in (xi,ze,th/2):
                a,b=first_two(th,sig,ze,direct)
                el=interp((xi,ze),tuple(-r*R(x) for r,x in zip(a,(xi,ze))),direct)
                m=interp((xi,ze),tuple(-r*R(x) for r,x in zip(b,(xi,ze))),direct)
                def g_sample(x):
                    psi=ev(roots(0,xi,ze,x),th)
                    integ=intat(roots(0,xi,ze,x),x)
                    return ev(D,x)*(ev(m,x)-psi*ev(el,x))-ev(P,x)*integ
                if direct:
                    G=interp(samples,tuple(g_sample(x) for x in samples),True)
                else:
                    ps=scale(vec(th,-1),th*(th-xi)*(th-ze))
                    T=vec(0,0,0,-xi*ze/6,(xi+ze)/12,Q(-1,20))
                    G=add(mul(D,add(m,scale(mul(ps,el),-1))),scale(mul(P,T),-1))
                assert polydeg(G)<=8 and G!=vec(0)
                assert all(ev(G,x)==g_sample(x) for x in samples+(th,xi,ze))
                Gred=divroot(divroot(G,xi),ze)
                assert polydeg(Gred)<=6
                assert ev(N,ze)==-ev(G,th)*(ze-xi)*ev(D,ze)/ev(D,th)
                cross_num+=1
                for x in (Q(-3,5),Q(3,5),Q(1),sig):
                    if x in {0,th,xi,ze,1-v,1-z,1-t} or not ev(P,x)*ev(D,x): continue
                    f=roots(0,xi,ze)
                    assert ev(roots(0,xi,ze,x),th)==psi_closed(th,ze,x)
                    assert intat(roots(0,xi,ze,x),x)==T_closed(th,ze,x)
                    W=-1/R(x)
                    a63=W*ev(el,x)
                    ext=taps_card((xi,ze,x),x,(a63,th)) if direct else from_moms((xi,ze,x),x,(a63,th))
                    row=(x-a63-sum(ext),Q(0),a63,*ext)
                    c=(Q(0),sig,th,xi,ze,x)
                    assert all(exact_mom(row,c,x,j) for j in range(4))
                    rawB=weighted(row,c,4)-x**5/5
                    assert rawB==a63*psi_closed(th,ze,x)-T_closed(th,ze,x)
                    assert ev(G,x)==ev(P,x)*(rawB-W*ev(m,x))
                    assert row[5]==(intat(f,x)-a63*ev(f,th))/ev(f,x)
                    raw6+=1
                for k,di in ((Q(-2),Q(4,3)),(Q(1),Q(0)),(Q(5,3),Q(-1,7))):
                    target=return_check(th,sig,ze,k,di,direct)
                    assert ev(G,th)==ev(D,th)*(ev(m,th)+R(th)*target)
                    returned+=1
                profiles+=1

# Genuine numerator slope drop allowed: independently prescribe affine l=1.
th,ze=Q(1,5),Q(4,5)+Q(1,10)
xi=2*th
a,b=first_two(th,xi,ze,direct)
P=interp((xi,ze),tuple(-ev(D,x)/r for x,r in zip((xi,ze),a)),direct)
el=interp((xi,ze),tuple(-r*ev(P,x)/ev(D,x) for r,x in zip(a,(xi,ze))),direct)
m=interp((xi,ze),tuple(-r*ev(P,x)/ev(D,x) for r,x in zip(b,(xi,ze))),direct)
assert el==vec(1) and polydeg(m)==1
ps=scale(vec(th,-1),th*(th-xi)*(th-ze))
T=vec(0,0,0,-xi*ze/6,(xi+ze)/12,Q(-1,20))
G=add(mul(D,add(m,scale(mul(ps,el),-1))),scale(mul(P,T),-1))
assert polydeg(G)<=7 and polydeg(divroot(divroot(G,xi),ze))<=5

print(f"three inverse literal samples / projective quadratics = {len(tail)} (includes headed numeric origin)")
print(f"exact degree-six immediate-return polynomials = {sextics}, including {denom_drop} lower-degree P controls")
print(f"forward affine-profile pairs / cross-numerator identities = {profiles}/{cross_num}")
print(f"literal exterior quartic and diagonal controls = {raw6}")
print(f"literal theta-return amplitude/diagonal controls = {returned}")
print("slope drop, fixed forbidden factors, leading coefficient and raw sigma resonances verified exactly")
print("No characteristic reduction or statement excluding the whole real chart.")
