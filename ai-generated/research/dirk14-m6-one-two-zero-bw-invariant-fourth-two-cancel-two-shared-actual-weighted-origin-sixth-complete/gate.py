#!/usr/bin/env python3
"""True fifth-to-sixth ghost cuts and an independently recomputed sixth signed read."""
import gc
from ast import For,Module,parse
from hashlib import sha256
from itertools import permutations
from os import environ,pathsep
from pathlib import Path
from sys import argv
from types import ModuleType
assert argv[1:] in ([],['direct'])
direct=bool(argv[1:])
# Retain FLINT contexts until all their quotient elements are gone.
if not direct:gc.disable()
here=Path(__file__).resolve().parent
roots=tuple(Path(r).resolve() for r in environ.get('RK_M5_INPUT_ROOTS',str(here.parent)).split(pathsep))
pins=dict(line.split('\t') for line in (here/'PINNED.tsv').read_text().splitlines()[1:])
name,expected=next((n,h) for n,h in pins.items() if n.endswith('-late-bank-recovery'))
file=next(r/name/'gate.py' for r in roots if (r/name/'SHA256SUMS').is_file() and
          sha256((r/name/'SHA256SUMS').read_bytes()).hexdigest()==expected)
tree=parse(file.read_text(),filename=str(file))
assert isinstance(tree.body[-1],For) and not any(isinstance(n,For) for n in tree.body[:-1])
B=ModuleType('weighted_origin_late')
B.__file__=str(file)
exec(compile(Module(body=tree.body[:-1],type_ignores=tree.type_ignores),str(file),'exec'),B.__dict__)
A,E,M,S,T,RR,fifth,zquot,solve,powerrow,evaluate,qnorm,qmat,subdet,expansion,data=(
    getattr(B,n) for n in ('A','E','M','S','T','RR','fifth','zquot','solve','powerrow','evaluate',
                          'qnorm','qmat','subdet','expansion','data'))
assert B.direct==direct

def qinv(K,a):
    """Independent univariate-tower inverse by a literal 2 by 2 map."""
    Q=type(a)
    ((c,d),(e,f))=qmat(K,a)
    n=c*f-e*d
    x=n.inverse() if direct else K(1)/n
    ib=Q((f*x,-e*x))
    assert a*ib==1
    return ib

def pad44(K,Q,F,G):
    if not direct:
        return subdet(Q,expansion(Q,F,G,4,4))
    # Direct gets the same padded resultant from the multiplication map
    # modulo the monic F whenever its top coefficient is a unit.
    # The fully padded division-free route covers any exceptional factor.
    try:
        inv=qinv(K,F[4])
    except (AssertionError,ZeroDivisionError):
        return subdet(Q,expansion(Q,F,G,4,4))
    f=tuple(c*inv for c in F[:4])
    v=tuple(G[i]-G[4]*f[i] for i in range(4))
    cols=[]
    for _ in range(4):
        cols.append(v)
        v=tuple((v[i-1] if i else Q(0))-f[i]*v[3] for i in range(4))
    return F[4]**4*subdet(Q,tuple(zip(*cols)))


def actual_fifth(K,R,ts,ds,s,info):
    q,_=fifth(K,R,ts,ds,s,info)
    uq=R([v/q[-1] for v in q])
    Q=zquot(K,R,uq)
    x,H,K1,L4,L5,P3,L0,Q0,*_=info
    # p4 and B are known units or integral respectively.
    D=A.interp((K(0),)+ts,(K(0),)+ds,x)
    p1,p2,p3,p4=(D[i] for i in range(1,5)); div=1/p4
    LD=p2+p3*L4+p4*L5
    IP=sum(D[i]*s**(i+1)/(i+1) for i in range(1,5))
    IYP=sum(D[i]*s**(i+2)/(i+2) for i in range(1,5))
    aa=(K1(s)-s*H(s)-p1-p2*L4(s)-p3*L5(s)+s*LD(s))*div
    bb=(s*IP-IYP)*div
    onesQ=Q((0,1))
    inverseQ=Q((0,-q[-1]/q[0]))-Q(q[1]/q[0])
    assert inverseQ*onesQ==1
    Ls=Q(aa)+Q(bb)*inverseQ
    rhs=tuple(map(Q,(s**2/2,s**3/3,s**4/4,s**5/5,s**6/6)))
    rhs=tuple(a+onesQ*b for a,b in zip(rhs,(Q(0),Q(1),Q(L4(s)),Q(L5(s)),Ls)))
    inv=powerrow(K,ts+(s,))
    big=tuple(tuple(Q(v) for v in row) for row in inv)
    tps=solve(big,rhs)
    Ks=sum(Q(u**2)*Q(d)*a for u,d,a in zip(ts,ds,tps))+Q(s**2)*onesQ*tps[-1]
    Ks=Ks*inverseQ
    lam=(Ls-Q(L0(s)))*Q(K(1)/P3(s))
    mu=(Ks-Q(Q0(s)))*Q(K(1)/P3(s))
    L6=tuple(Q(L0[i])+Q(P3[i])*lam for i in range(4))
    K2=tuple(Q(Q0[i])+Q(P3[i])*mu for i in range(4))
    # Verify literal unused lower weighted readings as a check.
    for j,f0 in enumerate((H,K1)):
        assert sum(Q(t**j)*Q(d)*a for t,d,a in zip(ts,ds,tps))+Q(s**j)*onesQ*tps[-1]==onesQ*Q(f0(s))
    return Q,onesQ,L6,K2

def next_gap(K,R,ts,ds,s,info):
    Q,u,L6,K2=actual_fifth(K,R,ts,ds,s,info)
    x,H,K1,L4,L5,*_=info
    nodes=ts+(s,)
    g=powerrow(K,nodes)
    def c(f):return tuple(Q(f[i]) for i in range(4))
    g=tuple(solve(tuple(tuple(Q(v) for v in row) for row in g),
                  (Q(0),Q(int(k==0)),c(L4)[k],c(L5)[k],L6[k])) for k in range(4))
    ds=tuple(map(Q,ds))+(u,)
    gg=[tuple(sum(a*d*Q(t**j) for a,t,d in zip(row,nodes,ds)) for row in g) for j in range(3)]
    F=tuple(Q(K1[i])-Q(H[i-1] if i else 0)- (gg[1][i] if i<4 else Q(0))+
            (gg[0][i-1] if i else Q(0)) for i in range(5))
    G=tuple((K2[i] if i<4 else Q(0))-Q(K1[i-1] if i else 0)-(gg[2][i] if i<4 else Q(0))+
            (gg[1][i-1] if i else Q(0)) for i in range(5))
    nf=qnorm(K,pad44(K,Q,F,G))
    return nf, Q, u, L6, K2

def sixth_gate(K,R,ts,ds,s,t,info,atest):
    Q,u,L6c,K2c=atest
    x,H0,K10,L4,L5,*_=info
    def evq(cs):
        return evaluate(cs,Q(t))
    H,K1,K2=Q(H0(t)),Q(K10(t)),evq(K2c)
    L6=evq(L6c)
    T=Q(t)
    nodes=ts+(s,t)
    m=powerrow(K,nodes)
    us=tuple(map(Q,ds))+(u,)
    C=tuple(Q(v) for v in solve(m,tuple(t**(k+1)/(k+1) for k in range(1,7))))
    V=solve(tuple(tuple(Q(v) for v in row) for row in m),
            (Q(0),Q(1),Q(L4(t)),Q(L5(t)),L6,Q(0)))
    W=tuple(Q(row[-1]) for row in m)
    assert all(len(v)==6 for v in (C,V,W))
    srows=[tuple(Q(ti**j*(ti-t))*ui for ti,ui in zip(nodes,us)) for j in range(2)]
    target=(K1-T*H,K2-T*K1)
    dot=lambda xs,ys:sum(a*b for a,b in zip(xs,ys))
    rc,vc,wc=(tuple(dot(ws,v) for ws in srows) for v in (C,V,W))
    vc=tuple(a-b for a,b in zip(vc,target))
    ds_eq=vc[0]*wc[1]-vc[1]*wc[0]
    nv=rc[1]*wc[0]-rc[0]*wc[1]
    nw=vc[1]*rc[0]-vc[0]*rc[1]
    Cw=tuple(a*ds_eq+b*nv+d*nw for a,b,d in zip(C,V,W))
    # A further paid actual Nd reading. Polynomialized also on det=0.
    rem=(dot(us,Cw)-nv*H)*ds_eq+nv*Cw[-1]
    if direct:
        ds_i=qinv(K,ds_eq)
        vv,ww=nv*ds_i,nw*ds_i
        taps=tuple(a+b*vv+c*ww for a,b,c in zip(C,V,W))
        assert all(a+b*vv+c*ww==0 for a,b,c in zip(rc,vc,wc))
        rd=dot(us,taps)+vv*taps[-1]-vv*H
        assert rem==rd*ds_eq**2
    return qnorm(K,ds_eq),qnorm(K,rem)

for p in (202751,202987):
    A.p=M.p=T.p=p
    labels=E.set_prime(p,direct)
    assert labels==M.E.set_prime(p,direct)
    RR.init(E,p,(0,1))
    n=m0=0; ng=ns=dd=1
    for ts0 in permutations(labels+(1,),4):
        if 1 not in ts0:continue
        m,*_=S.opening_complement(*ts0)
        for K,R,ts,ds,d in S.openings(*ts0,m):
            ind=tuple(i for i,t in enumerate(ts0) if t!=1)
            rest=tuple(K(y) for y in labels if y not in ts0)
            info=data(K,R,ts,ds,ind)
            for s in rest:
                nf,Q,u,L6,K2=next_gap(K,R,ts,ds,s,info)
                assert nf!=K(0)
                ng=ng*A.norm(nf,d)%p
                n+=d
                atest=(Q,u,L6,K2)
                for t in rest:
                    if t==s:continue
                    dn,nf=sixth_gate(K,R,ts,ds,s,t,info,atest)
                    assert dn!=K(0) and nf!=K(0)
                    dd=dd*A.norm(dn,d)%p
                    ns=ns*A.norm(nf,d)%p
                    m0+=d
    assert (n,m0)==(4320,8640)
    print(p,'genuine after-fifth weighted-prefix roots:',n,'padded quartic norm',ng,flush=True)
    print(p,'actual 6th weighted prefix roots:',m0,'linear pivot/read norms',dd,ns,flush=True)
