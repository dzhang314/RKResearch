"""Exact physical3 silent full-rank ninth host-repeat exclusion."""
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
        for j,y in enumerate(b):
            c[i+j]=(c[i+j]+x*y)%p
    return tr(c)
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
def prod(xs): return reduce(lambda a,b:a*b%p,xs,1)
def data(a,kappa,R):
    K=kappa*inv(a)%p
    s=K*inv(2)%p
    P=hull(r*inv(a)%p for r in R if r not in (a,kappa))
    Ps=ev(P,s)
    I=[ev(J([0]*j+P),1) for j in range(3)]
    Ztheta=(I[2]-K*I[1])*inv(s)*inv(s-K)%p
    Zk=(s*I[1]-I[2])*inv(K)*inv(s-K)%p
    B0=(I[0]-Ztheta-Zk)*inv(P[0])%p
    A3=hull([s,K,1])
    L=[ev(J([0]*j+A3),1) for j in range(3)]
    A0=A3[0]
    D=tr([L[1],-L[0]+B0*A0])
    N=tr([L[2],-L[1]])
    B2=hull([0,K,1])
    MM=[ev(J([0]*j+B2),1) for j in range(3)]
    g=tr([-s*s*P[0],-s*(s*P[1]+P[0]),s**3+Ps])
    F=sub(add(sc(D,MM[2]),sc(mul([0,1],N),MM[0])),
          sc(add(mul([0,1],D),N),MM[1]))
    E=sub(mul(F,g),sc(mul(mul(sub(sc(D,s),N),[0,0,1]),[K,-1]),
                        Ztheta*s*(s-K)*(s-1)))
    return K,s,P,Ps,I,Ztheta,Zk,B0,A0,L,D,N,g,MM,E

R=tuple(x for x in range(p) if ev([-1,20,-120,300,-330,132],x)==0)
assert R==(7,21,57,93,107) and 132%p and 0 not in R and 1 not in R
extra=[[],[],[]]
for a in R:
    for kappa in R:
        if a==kappa: continue
        K,s,P,Ps,I,Ztheta,Zk,B0,A0,L,D,N,g,MM,E=data(a,kappa,R)
        assert s and (s-1)%p and (K-1)%p and L[1]
        dn=(L[2]*(D[1] if len(D)>1 else 0)+L[1]*D[0])%p
        x0=L[2]*inv(L[1])%p
        y0=((MM[1]-x0*MM[0])*ev(g,x0)
            -Ztheta*s*(s-K)*(s-1)*x0*x0*(K-x0))%p
        for xs,v in zip(extra,(L[1],dn,y0)):
            assert v
            xs.append(v)
assert [len(xs) for xs in extra]==[20]*3
assert [prod(xs) for xs in extra]==[45,33,85]
print('mod113 all20 extra-repeat and affine guards products45,33,85')

p=1021
R=tuple(x for x in range(p) if ev([-1,20,-120,300,-330,132],x)==0)
assert R==(334,395,511,627,688) and 132%p and 0 not in R and 1 not in R
full=(0,1)+R
def omega(x):
    f=hull(y for y in full if y!=x)
    return ev(J(f),1)*inv(ev(f,x))%p

leaders=[]
tail_leaders=[]
all_norms=[]
res_norms=[]
for a in R:
    for kappa in R:
        if a==kappa: continue
        fixed=[r for r in R if r not in (a,kappa)]
        K,s,P,Ps,I,Zt,Zk0,B0,A0,L,D,N,g,MM,E=data(a,kappa,R)
        pk=ev(P,K)
        G=E
        assert len(G)==5 and G[4]
        leaders.append(G[4])
        norms=[]
        Z,O,x=[0],[1],[0,1]
        def red(a): return divide(a,G)[1]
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
            n=len(G)-1
            cols=[red([0]*j+a) for j in range(n)]
            B=[[cols[j][i] if i<len(cols[j]) else 0 for j in range(n)]
               for i in range(n)]
            d=1
            for i in range(n):
                k=next((j for j in range(i,n) if B[j][i]),None)
                if k is None: return 0
                if k!=i:
                    B[k],B[i]=B[i],B[k]
                    d=-d%p
                v=B[i][i]
                d=d*v%p
                u=inv(v)
                for j in range(i+1,n):
                    f=B[j][i]*u%p
                    for l in range(i,n):
                        B[j][l]=(B[j][l]-f*B[i][l])%p
            return d
        def req(a,tag):
            n=norm(a)
            assert n,(tag,s,K, G,a)
            norms.append(n)
            return a
        def ei(a,tag):
            req(a,tag)
            r,s0,t,u=G,a,Z,O
            while any(s0):
                q,v=divide(r,s0)
                r,s0,t,u=s0,v,u,sub(t,mul(q,u))
            assert len(r)==1 and r[0]
            ans=red(sc(t,inv(r[0])))
            assert em(a,ans)==O
            return ans
        def ed(a,b,tag): return em(a,ei(b,tag))

        # Polynomials over the full quadratic coefficient algebra.
        SO=[O]
        def st(a):
            while len(a)>1 and not any(a[-1]): a.pop()
            return a
        def sa(a,b):
            return st([ea(a[i] if i<len(a) else Z,
                          b[i] if i<len(b) else Z)
                       for i in range(max(len(a),len(b)))])
        def ss(a,c): return st([em(v,c) for v in a])
        def sw(a,b): return sa(a,ss(b,[-1]))
        def sm(a,b):
            c=[Z]*(len(a)+len(b)-1)
            for i,x0 in enumerate(a):
                for j,y0 in enumerate(b):
                    c[i+j]=ea(c[i+j],em(x0,y0))
            return st(c)
        def se(f,a):
            return reduce(lambda v,c:ea(em(v,a),c),f[::-1],Z)
        def sJ(f): return [Z]+[ec(v,inv(i+1)) for i,v in enumerate(f)]
        def shull(rs): return reduce(lambda f,x0:sm(f,[ec(x0,-1),O]),rs,SO)
        def sdet(M):
            a,b,c=M
            return sa(sw(sm(a[0],sw(sm(b[1],c[2]),sm(b[2],c[1]))),
                         sm(a[1],sw(sm(b[0],c[2]),sm(b[2],c[0])))),
                      sm(a[2],sw(sm(b[0],c[1]),sm(b[1],c[0]))))

        # Explicit clock/endpoint guards, including the possible repeats.
        for tag,v in [('s',[s]),('s-1',[s-1]),('K',[K]),('K-1',[K-1]),
                      ('P(s)',[Ps]),('P(K)',[pk]),('x',x),
                      ('x-s',es(x,[s])),('x-K',es(x,[K])),('x-1',es(x,O))]:
            req(v,tag)
        y=ed(pe(N,x),pe(D,x),'y denom')
        for tag,v in [('y',y),('y-s',es(y,[s])),('y-K',es(y,[K])),
                      ('y-x',es(y,x)),('y-1',es(y,O))]:
            req(v,tag)
        Ztheta=req([Zt],'Ztheta')
        Zk=[Zk0]
        nodes=[Z,[s],[K],x,y,O]
        def cw(i):
            f=shull(v for j,v in enumerate(nodes) if j!=i)
            return ed(se(sJ(f),O),se(f,nodes[i]),'cardinal')
        BK,Bx,By=cw(2),cw(3),cw(4)
        Bend=req(cw(5),'Bend')
        Wpool=es(ec(BK,pk),Zk)
        wx=req(pe(P,x),'Px')
        wy=req(pe(P,y),'Py')
        w3=req(ed(ec(wx,s**3),em(ep(x,2),es([K],x)),'w3 denom'),'w3')
        w4=ec(w3,-4)
        wend=ev(P,1)
        req([wend],'P1')
        ry=ed(wy,w3,'ry')
        m1=ec(es(ep(y,2),ec(ry,s*s)),inv(2))
        m2=ec(es(ep(y,3),ec(ry,s*s*s)),inv(3))
        m3=ec(es(ep(y,4),em(ry,ec(es([2*s*s],ec(y,s)),s*s))),inv(4))
        Ls=ed(esum([m3,em(m2,ec(ea([K],x),-1)),em(m1,ec(x,K))]),
              eprod([[s],[s-K],es([s],x)]),'Ls denom')
        Lx=ed(esum([m3,ec(m2,-s-K),ec(m1,s*K)]),
              eprod([x,es(x,[s]),es(x,[K])]),'Lx denom')
        qx=esum([ec(es([s],x),K),
                  ed(ec(es(x,[s]),s*s),ec(es(x,[K]),3),'qx')])
        Ax=em(wx,qx)
        Ay=esum([eprod([[K],es([s],y),wy]),ec(em(Ls,w3),s-K),
                  eprod([es(x,[K]),Lx,wx])])
        qy=ed(Ay,wy,'qy')
        Hterm=ec(es(em(BK,w4),ec(Wpool,4)),s*s*inv(3)%p)
        qend=ed(ec(esum([Hterm,em(Bx,Ax),em(By,Ay)]),-1),
                ec(Bend,wend),'qend')
        qK=esum([ed(eprod([qx,es([K],y),[K-1]]),
                     eprod([es(x,y),es(x,O)]),'qKx'),
                  ed(eprod([qy,es([K],x),[K-1]]),
                     eprod([es(y,x),es(y,O)]),'qKy'),
                  ed(eprod([qend,es([K],x),es([K],y)]),
                     eprod([es(O,x),es(O,y)]),'qKend')])
        gamma=ed(es([-s*s],qK),es(w4,[pk]),'gamma denom')
        w5=ed([-s*s],ec(gamma,3),'w5 denom')
        for tag,v in [('w4',w4),('w4-pk',es(w4,[pk])),('w5',w5),
                      ('w5-w4',es(w5,w4)),('w5-pk',es(w5,[pk]))]:
            req(v,tag)
        M3=shull([x,y,O])

        host=(1-kappa)%p
        RR=[(1-r)%p for r in fixed]
        PR=hull(RR)
        PRp=ev(PR,host)
        PRd=der(PR)
        assert PRp and host
        h2=host*host%p
        h3=host*h2%p
        sigma1=sum(RR)%p
        sigma2=sum(r*t for r,t in combinations(RR,2))%p
        ZZ=[(h3*(h2-host*sigma1+sigma2)-h2*PRp)%p,
            (h3*(host-sigma1)+9*host*PRp)%p,(h3-6*PRp)%p]
        assert ZZ[2]
        tail_leaders.append(ZZ[2])
        ys=[(1-r)*inv(a)%p for r in RR]+[K]
        for T,U in combinations(RR,2):
            N=(3*h2-4*host*(T+U)+6*T*U)%p
            Lam=(host*ev(PRd,host)*inv(PRp)+2)%p
            denw=(N+(host-T)*(host-U)*Lam)%p
            assert denw
            wm=pk*N*inv(denw)%p
            for tag,v in [('N',[N]),('wmden',[denw]),('wm',[wm]),
                          ('wm-pk',[wm-pk]),('wm-w4',es([wm],w4)),
                          ('wm-w5',es([wm],w5))]:
                req(v,tag)
            ell=eprod(ed(es([pk],w),ec(w,-1),'ell denominator')
                      for w in (w4,w5,[wm]))
            bc=[[omega((1-r)%p)*r*r*(r-host)**2*ev(PRd,r)%p]
                for r in RR]
            bc.append(ed([omega(kappa)*h3*(host-T)*(host-U)*PRp
                          *inv(N)%p],ell,'host ell'))
            lin=[ss([[r],[-1]],em(b,se(M3,[Y])))
                 for r,b,Y in zip(RR+[host],bc,ys)]
            MM=[[sw(ss(lin[0],[pow(ys[0],k,p)]),
                     ss(lin[j],[pow(ys[j],k,p)]))
                 for k in range(3)] for j in (1,2,3)]
            det=sdet(MM)
            # Exact remainder and resultant with the fixed tail quadratic.
            remz=det[:]
            while len(remz)>2:
                d=len(remz)-3
                c=ec(remz[-1],inv(ZZ[2]))
                remz=sw(remz,[Z]*d+[ec(c,v) for v in ZZ])
            r0,r1=remz[0],remz[1] if len(remz)>1 else Z
            res=esum([ec(ep(r0,2),ZZ[2]),ec(em(r0,r1),-ZZ[1]),
                      ec(ep(r1,2),ZZ[0])])
            n=norm(res)
            assert n,(a,kappa,T,U,res)
            res_norms.append(n)
        assert len(norms)==73
        all_norms.extend(norms)
assert len(leaders)==len(tail_leaders)==20
assert all(leaders) and prod(leaders)==41
assert all(tail_leaders) and prod(tail_leaders)==646
assert len(all_norms)==1460 and all(all_norms) and prod(all_norms)==311
assert len(res_norms)==60 and all(res_norms) and prod(res_norms)==96
print('mod1021 all20 fixed choices; quartic/tail leaders products41,646')
print('1460 checked unit norms product311; 60 resultant norms product96')
