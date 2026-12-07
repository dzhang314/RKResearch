"""Complete rank-deficient ninth host-repeat exclusion, exact F_787."""
from itertools import combinations
from functools import reduce
p=787

def tr(a):
    a=[v%p for v in a]
    while len(a)>1 and not a[-1]: a.pop()
    return a
def add(a,b):
    return tr([(a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0)
               for i in range(max(len(a),len(b)))])
def sc(a,c): return tr([v*c for v in a])
def sub(a,b): return add(a,sc(b,-1))
def mul(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j]=(c[i+j]+x*y)%p
    return tr(c)
def prod(xs): return reduce(lambda a,b:a*b%p,xs,1)
def inv(x): return pow(x%p,-1,p)
def ev(a,x): return reduce(lambda v,y:(v*x+y)%p,a[::-1],0)
def hull(xs): return reduce(lambda f,x:mul(f,[-x,1]),xs,[1])
def J(a): return [0]+[v*inv(i+1)%p for i,v in enumerate(a)]
def der(a): return [(i+1)*a[i+1]%p for i in range(len(a)-1)]
def divide(a,b):
    a=tr(a)
    q=[0]*max(1,len(a)-len(b)+1)
    while any(a) and len(a)>=len(b):
        d=len(a)-len(b)
        k=a[-1]*inv(b[-1])%p
        q[d]=k
        a=sub(a,[0]*d+sc(b,k))
    return tr(q),a
def rem(a,b): return divide(a,b)[1]
def gcd(a,b):
    while any(b): a,b=b,rem(a,b)
    return sc(a,inv(a[-1]))
def invpoly(a,G):
    r,s,t,u=G,a,[0],[1]
    while any(s):
        q,v=divide(r,s)
        r,s,t,u=s,v,u,sub(t,mul(q,u))
    assert len(r)==1 and r[0]
    v=rem(sc(t,inv(r[0])),G)
    assert rem(mul(a,v),G)==[1]
    return v
def det_numeric(A):
    a,b,c=A
    return (a[0]*(b[1]*c[2]-b[2]*c[1])
           -a[1]*(b[0]*c[2]-b[2]*c[0])
           +a[2]*(b[0]*c[1]-b[1]*c[0]))%p
def norm(a,G):
    cols=[rem([0]*j+a,G) for j in range(3)]
    return det_numeric([c+[0]*(3-len(c)) for c in cols])
def detpoly(A):
    a,b,c=A
    return add(sub(mul(a[0],sub(mul(b[1],c[2]),mul(b[2],c[1]))),
                   mul(a[1],sub(mul(b[0],c[2]),mul(b[2],c[0])))),
               mul(a[2],sub(mul(b[0],c[1]),mul(b[1],c[0]))))

R=tuple(x for x in range(p) if ev([-1,20,-120,300,-330,132],x)==0)
assert R==(21,253,394,535,767) and 132%p and 0 not in R and 1 not in R
full=(0,1)+R
assert len(set(full))==7
def omega(x):
    f=hull(y for y in full if y!=x)
    return ev(J(f),1)*inv(ev(f,x))%p

base=[]
norms=[]
early=[]
tail=[]
leaders=[]
cases=0
for a in R:
    for kappa in R:
        if a==kappa: continue
        roots=[r for r in R if r not in (a,kappa)]
        Ainv=inv(a)
        K=kappa*Ainv%p
        t=K*inv(2)%p
        q=ev([3,-20,30],t)
        D=ev([3,-30,120,-240,200],t)
        assert D and q and t
        u=t*q*inv(D)%p
        assert u and (u-t)%p and (u-K)%p
        P=hull(x*Ainv%p for x in roots)
        Ht=[0,ev([6,-40,60],t),ev([-20,150,-240],t),ev([15,-120,200],t)]
        for v in (t,u):
            Hv=ev(Ht,v)
            Pv=ev(P,v)
            assert Hv and Pv
            alpha=Pv*inv(Hv)%p
            h=sc(Ht,alpha)
            T=sub(P,h)
            assert len(T)==4 and T[-1]
            base.extend([D,q,t,u,(u-t)%p,(u-K)%p,Hv,Pv,T[3]])
            nm=norm(P,T)
            assert nm
            norms.append(nm)
            phi=J(mul([-K,1],h))
            Q2=rem(mul(phi,invpoly(P,T)),T)
            assert len(Q2)<=3 and rem(sub(phi,mul(P,Q2)),T)==[0]
            w3=ev(h,t)
            w4=-4*w3%p
            PK=ev(P,K)
            fp=ev(phi,K)
            qp=ev(Q2,K)
            den5=(qp*w4-fp)%p
            assert all([w3,w4,PK,(w4-PK)%p,fp,den5])
            w5=fp*(w4-PK)*inv(den5)%p
            early.extend([w3,w4,PK,(w4-PK)%p,fp,den5,w5,
                          (w5-w4)%p,(w5-PK)%p])
            assert all(early[-9:])

            host=1-kappa
            PRroots=[(1-r)%p for r in roots]
            PR=hull(PRroots)
            PRp=ev(PR,host)
            PRder=der(PR)
            assert host%p and PRp
            h2=host*host%p
            h3=host*h2%p
            s1=sum(PRroots)%p
            s2=sum(r*s for r,s in combinations(PRroots,2))%p
            Z=[(h3*(h2-host*s1+s2)-h2*PRp)%p,
               (h3*(host-s1)+9*host*PRp)%p,
               (h3-6*PRp)%p]
            assert Z[2]
            ys=[(1-r)*Ainv%p for r in PRroots]+[K]
            for r,s in combinations(PRroots,2):
                N=(3*h2-4*host*(r+s)+6*r*s)%p
                Lam=(host*ev(PRder,host)*inv(PRp)+2)%p
                wmden=(N+(host-r)*(host-s)*Lam)%p
                assert N and wmden
                wm=PK*N*inv(wmden)%p
                assert all([wm,(wm-PK)%p,(wm-w4)%p,(wm-w5)%p])
                ell=prod((PK-w)*inv(-w) for w in (w4,w5,wm))
                tail.extend([N,wmden,wm,(wm-PK)%p,(wm-w4)%p,
                             (wm-w5)%p,ell,Z[2],host%p,PRp])
                assert all(tail[-10:])
                bco=[omega((1-rho)%p)*rho*rho*(rho-host)**2
                     *ev(PRder,rho)%p for rho in PRroots]
                bco.append(omega(kappa)*h3*(host-r)*(host-s)*PRp
                           *inv(N)*inv(ell)%p)
                cs=[v*ev(T,y)%p for v,y in zip(bco,ys)]
                lin=[sc([x,-1],c) for x,c in zip(PRroots+[host%p],cs)]
                M=[[sub(sc(lin[0],pow(ys[0],i,p)),
                        sc(lin[j],pow(ys[j],i,p)))
                    for i in range(3)] for j in (1,2,3)]
                G=detpoly(M)
                assert len(G)==4 and G[-1] and gcd(Z,G)==[1]
                leaders.append(G[-1])
                cases+=1

assert cases==120
def receipt(v,n,q):
    assert len(v)==n and all(x%p for x in v) and prod(v)==q
receipt(base,360,784)
receipt(norms,40,679)
receipt(early,360,37)
receipt(tail,1200,757)
receipt(leaders,120,81)
print('mod787 all40 base and 120 paired cases')
print('360 base guards product784; 40 inverse norms product679')
print('360 early guards product37; 1200 tail guards product757')
print('120 cubic leaders product81; every gcd with tail quadratic 1')
