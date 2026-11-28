"""Literal SDD / one-D disjoint mixed chart, without an assumed scale rank."""
from pathlib import Path
import sys
from itertools import combinations
ROOT=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(ROOT/'sdirk-eight-all-dirty-seven-quadratic-both-s-both-two-s-disjoint-hl'))
from projection_hl import F,ip,strip,H,a,b,div_linear,CZ,Cq,D,N,k,ev
u,r0=a,b
Z,O=F(),F(1)
h=H/2;m=1+h
L3=lambda y:(y-h)**3-3*m*m*(y-h)/5
L4=lambda y:(y-h)**4-6*m*m*(y-h)**2/7+3*m**4/35
L0=L4(Z)
LA=[L0,-4*h**3+12*m*m*h/7,6*h*h-6*m*m/7,-4*h,O]
VA=[L3(Z),3*h*h-3*m*m/5,-3*h,O,Z]

def tap(ph,x):
    if ph=='S':
        f=k(x)/2
        return (f,f),[x,x-1,x-2,k(x)]
    return (k(x)/2,N(x)/(2*D(x))),[x,x-2,k(x),D(x),N(x),3*x-2]
def front_pair(front):
    p=u;q=2*u if front=='A' else 2-u
    (fp,fq),guards=tap(front,u)
    return p,q,fp,fq,guards
def rear_pair(rear,v):
    if rear=='A2':
        (gr,gt),guards=tap('A',v)
        return 2*v,gr,gt,guards
    if rear=='A3':
        (gt,gr),guards=tap('A',v/2)
        return v/2,gr,gt,guards
    (gr,gt),guards=tap('S',v)
    return 2-v,gr,gt,guards
def cubic(p,q):
    Lp,Lq=L4(p),L4(q)
    S=Lp*L3(q)-Lq*L3(p)
    A=(q-p)*Lq*L3(p)-p*S
    ax=(q-p)*Lp*Lq
    xx=[ax*VA[i]-A*LA[i]-(S*LA[i-1] if i else Z) for i in range(5)]+[-S]
    return div_linear(div_linear(xx,p),q)
def frame(front,rear=None,rank='lost'):
    assert rank in ('lost','regular')
    masks={};ga=[]
    def add(name,rows):
        assert all(rows),(name,'identically zero')
        assert all(not strip(ip(x.d),ga).total_degree() for x in rows),(name,[str(strip(ip(x.d),ga)) for x in rows])
        var=[ip(x.n) for x in rows]
        masks[name]=var;ga.extend(var)
    p,q,fp,fq,ag=front_pair(front)
    add('base',[H,m])
    add('front',ag)
    add('forward_clocks',[x-y for x,y in combinations([Z,H,p,q],2)])
    Lp,Lq=L4(p),L4(q)
    add('forward_legendre',[Lp,Lq])
    M=cubic(p,q);m0=M[0];m3=M[-1];MH=ev(M,H)
    add('required_graph',[m0,m3,MH])
    P=lambda y:y*(y-H)
    Pp,Pq=P(p),P(q)
    if rank=='lost':
        la=1-2*H*(Pp*(fq-O/2)-Pq*(fp-O/2))/(p*q*(q-p))
        if front=='S':assert not (la-(1+H*(2-H)))
        add('lambda',[la,la-1])
        den=la*m0-MH
        add('recover_d',[den])
        r=la*m0*H/den
    else:
        r=r0
    add('third_D_clocks',[r,r-H,r-p,r-q])
    if rank!='lost':
        la=MH*r/(m0*(r-H))
        add('lambda',[la,la-1])
    P0=ev(M,r)
    rL=lambda y:O/2+(la-1)*y/(2*H)
    cL=lambda y:2*L0*((1-y/H)*la+y/H)
    Ap,Aq=la*Lp/fp-cL(p),la*Lq/fq-cL(q)
    Kp,Kq=fp-rL(p),fq-rL(q)
    J=Pp*Aq-Pq*Ap;Delta=Pp*Kq-Pq*Kp
    n=lambda x:strip(ip(x.n),ga) if x else CZ.constant(0)
    if rank=='lost':assert not Delta
    else:add('nonzero_Delta',[Delta])
    eq=[P0,J] if rank=='lost' else [P0]
    if rear is not None:
        ts,gr,gt,bg=rear_pair(rear,H-r)
        add('rear_tap',bg)
        t=H-ts
        add('rear_S_clocks',[t,t-H,t-p,t-q,t-r])
        add('third_D_Legendre',[L4(r)])
        ES=(r-H)*ev(M,t)-2*(r-t)*MH*gt
        def line(x,rho):
            A=L4(x)/rho-cL(x)
            K=la*rho-rL(x)
            return Pp*A-P(x)*Ap,Pp*K-P(x)*Kp
        Jr,Dr=line(r,gr);Jt,Dt=line(t,gt)
        eq.append(ES)
        if rank=='lost':eq.append(Jr*Dt-Jt*Dr)
        else:eq.extend([Delta*Jr-J*Dr,Delta*Jt-J*Dt])
    assert all(not strip(ip(x.d),ga).total_degree() for x in eq)
    return [n(x) for x in eq],masks
