"""Exact complete offhost-repeat full-rank ninth exclusion."""
from itertools import combinations
from functools import reduce
p=113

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
        for j,y in enumerate(b): c[i+j]=(c[i+j]+x*y)%p
    return tr(c)
def psum(xs): return reduce(add,xs,[0])
def pprod(xs): return reduce(mul,xs,[1])
def prod(xs): return reduce(lambda a,b:a*b%p,xs,1)
def inv(x): return pow(x%p,-1,p)
def ev(a,x): return reduce(lambda v,y:(v*x+y)%p,a[::-1],0)
def hull(xs): return reduce(lambda f,x:mul(f,[-x,1]),xs,[1])
def J(f): return [0]+[v*inv(i+1)%p for i,v in enumerate(f)]
def der(a): return [a[i+1]*(i+1)%p for i in range(len(a)-1)]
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

def data(a,kappa,R,kind):
    K=kappa*inv(a)%p
    P=hull(r*inv(a)%p for r in R if r not in (a,kappa))
    I=[ev(J([0]*j+P),1) for j in range(3)]
    b0=(I[0]-I[1]*inv(K))*inv(P[0])%p
    b1=(I[2]*inv(K)-I[1])*inv(P[0])%p
    X,X2,X3=[0,1],[0,0,1],[0,0,0,1]
    if kind=='s':
        s=K
        T=2*s%p
        Ps=ev(P,s)
        ZK=(T*I[1]-I[2])*inv(K)*inv(T-K)%p
        B0=(b0+b1*inv(T))%p
        A3=hull([s,T,1])
        L=[ev(J([0]*j+A3),1) for j in range(3)]
        D=tr([L[1],-L[0]+B0*A3[0]])
        N=tr([L[2],-L[1]])
        B2=hull([0,T,1])
        M=[ev(J([0]*j+B2),1) for j in range(3)]
        g=tr([-s*s*P[0],-s*(s*P[1]+P[0]),s**3+Ps])
        F=sub(add(sc(D,M[2]),sc(mul(X,N),M[0])),
              sc(add(mul(X,D),N),M[1]))
        E=sub(mul(F,g),sc(mul(mul(sub(sc(D,s),N),X2),[T,-1]),
                          ZK*s*(s-T)*(s-1)))
        origin=sub(mul([M[1],-M[0]],g),
                   sc(mul(X2,[T,-1]),ZK*s*(s-T)*(s-1)))
        return K,P,D,N,E,origin

    # Polynomials in the clock Y with coefficients polynomial in S.
    def ym(f,g):
        out=[[0]]*(len(f)+len(g)-1)
        for i,x in enumerate(f):
            for j,y in enumerate(g): out[i+j]=add(out[i+j],mul(x,y))
        return out
    def yh(rs): return reduce(lambda f,r:ym(f,[sc(r,-1),[1]]),rs,[[1]])
    def integ(f,j): return psum(sc(v,inv(i+j+1)) for i,v in enumerate(f))
    H4=yh([X,sc(X,2),[K],[1]])
    J0=integ(H4,0)
    N=integ(H4,1)
    D=sub(J0,add(sc(X2,2*K*b0),sc(X,K*b1)))
    g2=add(X3,P)
    g1=sc(mul(X,add(sc(X,P[1]),[P[0]])),-1)
    g0=sc(X2,-P[0])
    gK=psum([sc(g2,K*K),sc(g1,K),g0])
    As=yh([X,sc(X,2),[1]])
    Ls1,Ls2=integ(As,1),integ(As,2)
    Zpoly=[I[2],-2*I[1]]
    if kind=='y':
        E=psum([pprod([g2,N,N]),pprod([g1,N,D]),pprod([g0,D,D])])
        origin=None
    else:
        E=sub(mul(sub(mul(Ls2,D),mul(Ls1,N)),gK),
              sc(pprod([X3,Zpoly,sub(sc(D,K),N)]),K-1))
        origin=sub(mul(Ls1,gK),sc(mul(X3,Zpoly),K-1))
    return K,P,D,N,E,origin

R=tuple(x for x in range(p) if ev([-1,20,-120,300,-330,132],x)==0)
assert R==(7,21,57,93,107) and 132%p and 0 not in R and 1 not in R
ex={'s':[],'x':[]}
for a in R:
    for kappa in R:
        if a==kappa: continue
        for kind in ('s','x'):
            K,P,D,N,E,origin=data(a,kappa,R,kind)
            assert len(N)-1==(1 if kind=='s' else 2)
            assert N[-1] and gcd(N,origin)==[1]
            ex[kind].append(N[-1])
assert len(ex['s'])==len(ex['x'])==20
assert prod(ex['s'])==54 and prod(ex['x'])==2
print('mod113 all40 origin-repeat gcds 1; N leader products54,2')

p=1277
R=tuple(x for x in range(p) if ev([-1,20,-120,300,-330,132],x)==0)
assert R==(340,561,639,717,938) and 132%p and 0 not in R and 1 not in R
full=(0,1)+R
def omega(x):
    f=hull(y for y in full if y!=x)
    return ev(J(f),1)*inv(ev(f,x))%p

Dleads=[]
Nleads=[]
Eleads={'s':[],'x':[],'y':[]}
tail_leads=[]
all_norms=[]
res_norms={'s':[],'x':[],'y':[]}
for a in R:
    for kappa in R:
        if a==kappa: continue
        for kind in ('s','x','y'):
            K,P,D,N,E,origin=data(a,kappa,R,kind)
            deg=4 if kind=='s' else 7
            ddeg=1 if kind=='s' else 2
            assert len(E)-1==deg and E[-1]
            assert len(D)-1==len(N)-1==ddeg
            assert D[-1] and N[-1] and gcd(D,N)==[1]
            Dleads.append(D[-1]); Nleads.append(N[-1])
            Eleads[kind].append(E[-1])

            Z,O,t=[0],[1],[0,1]
            norms=[]
            def red(a): return rem(a,E)
            def ea(a,b): return red(add(a,b))
            def es(a,b): return red(sub(a,b))
            def ec(a,c): return red(sc(a,c))
            def em(a,b): return red(mul(a,b))
            def ep(a,n): return reduce(em,[a]*n,O)
            def esum(xs): return reduce(ea,xs,Z)
            def eprod(xs): return reduce(em,xs,O)
            def pe(f,a):
                return reduce(lambda v,c:ea(em(v,a),[c]),f[::-1],Z)
            def norm(a):
                n=deg
                cols=[red([0]*j+a) for j in range(n)]
                B=[[cols[j][i] if i<len(cols[j]) else 0 for j in range(n)]
                   for i in range(n)]
                d=1
                for i in range(n):
                    k=next((j for j in range(i,n) if B[j][i]),None)
                    if k is None: return 0
                    if k!=i:
                        B[i],B[k]=B[k],B[i]
                        d=-d%p
                    v=B[i][i]
                    d=d*v%p
                    u=inv(v)
                    for j in range(i+1,n):
                        f=B[j][i]*u%p
                        for l in range(i,n):
                            B[j][l]=(B[j][l]-f*B[i][l])%p
                return d
            def req(a):
                n=norm(a)
                assert n,(kind,E,a)
                norms.append(n)
                return a
            def ei(a):
                req(a)
                r,s,v,u=E,a,Z,O
                while any(s):
                    q,rr=divide(r,s)
                    r,s,v,u=s,rr,u,sub(v,mul(q,u))
                assert len(r)==1 and r[0]
                ans=red(sc(v,inv(r[0])))
                assert em(a,ans)==O
                return ans
            def ed(a,b): return em(a,ei(b))

            other=ed(pe(N,t),pe(D,t))
            s=[K] if kind=='s' else t
            x=t if kind=='s' else ([K] if kind=='x' else other)
            y=[K] if kind=='y' else other
            T=ec(s,2)
            nodes=[Z,s,T,x,y,O]
            for i in range(6):
                for j in range(i+1,6):
                    req(es(nodes[j],nodes[i]))
            m4=[T,x,y,O] if kind=='s' else [s,T,other,O]
            for v in m4: req(pe(P,v))
            assert len(norms)==20
            all_norms.extend(norms)

            RR=[(1-r)%p for r in R if r not in (a,kappa)]
            host=(1-kappa)%p
            PR=hull(RR)
            PRp=ev(PR,host); PRd=der(PR)
            assert host and PRp
            h2=host*host%p; h3=host*h2%p
            s1=sum(RR)%p
            s2=sum(r*t0 for r,t0 in combinations(RR,2))%p
            Z2=[(h3*(h2-host*s1+s2)-h2*PRp)%p,
                (h3*(host-s1)+9*host*PRp)%p,(h3-6*PRp)%p]
            assert Z2[2]
            tail_leads.append(Z2[2])
            ys=[(1-r)*inv(a)%p for r in RR]
            cs=[ec(eprod(es([Y],v) for v in m4),
                   omega((1-r)%p)*r*r*(r-host)**2*ev(PRd,r))
                for r,Y in zip(RR,ys)]

            # Degree-two determinant in tail clock, coefficients in quotient.
            def st(f):
                while len(f)>1 and not any(f[-1]): f.pop()
                return f
            def sa(f,g):
                return st([ea(f[i] if i<len(f) else Z,
                              g[i] if i<len(g) else Z)
                           for i in range(max(len(f),len(g)))])
            def ss(f,c): return st([em(v,c) for v in f])
            def sw(f,g): return sa(f,ss(g,[-1]))
            def sm(f,g):
                out=[Z]*(len(f)+len(g)-1)
                for i,x0 in enumerate(f):
                    for j,y0 in enumerate(g):
                        out[i+j]=ea(out[i+j],em(x0,y0))
                return st(out)
            lin=[ss([[r],[-1]],c) for r,c in zip(RR,cs)]
            aa=sw(lin[0],lin[1])
            bb=sw(ss(lin[0],[ys[0]]),ss(lin[1],[ys[1]]))
            cc=sw(lin[0],lin[2])
            dd=sw(ss(lin[0],[ys[0]]),ss(lin[2],[ys[2]]))
            G=sw(sm(aa,dd),sm(bb,cc))
            remz=G[:]
            while len(remz)>2:
                d=len(remz)-3
                c=ec(remz[-1],inv(Z2[2]))
                remz=sw(remz,[Z]*d+[ec(c,v) for v in Z2])
            r0,r1=remz[0],remz[1] if len(remz)>1 else Z
            res=esum([ec(ep(r0,2),Z2[2]),ec(em(r0,r1),-Z2[1]),
                      ec(ep(r1,2),Z2[0])])
            n=norm(res)
            assert n,(a,kappa,kind)
            res_norms[kind].append(n)

assert len(Dleads)==len(Nleads)==len(tail_leads)==60
assert prod(Dleads)==759 and prod(Nleads)==458 and prod(tail_leads)==375
assert [len(Eleads[k]) for k in ('s','x','y')]==[20]*3
assert [prod(Eleads[k]) for k in ('s','x','y')]==[780,470,86]
assert len(all_norms)==1200 and all(all_norms) and prod(all_norms)==733
assert [len(res_norms[k]) for k in ('s','x','y')]==[20]*3
assert [prod(res_norms[k]) for k in ('s','x','y')]==[120,657,1094]
print('mod1277 all60 degree4/7/7 cases; D,N gcds1; fixed tail units')
print('1200 checked unit norms product733; 60 resultant norms product1103')
