#!/usr/bin/env python3
"""Independent exact terminal cofactor fit checks for all five nonlocal live-bw counts."""
from functools import reduce
from hashlib import sha256
from itertools import combinations
from math import prod,isqrt,comb
from sys import argv
from flint import nmod_poly,nmod_mat

assert len(argv)==2 and argv[1] in ("fast","direct")
direct=argv[1]=="direct"
D=(1,-27,225,-825,1485,-1287,429)
for p in (1237,1361,202751,202987):
    assert p>41 and 429%p and all(p%i for i in range(2,isqrt(p)+1))
    P=lambda xs=(0,):nmod_poly(list(xs),p)
    M=lambda xs:nmod_mat(xs,p)
    X=P([0,1]);one=P([1]);z=P()
    inv=lambda x:pow(int(x)%p,-1,p)
    hull=lambda rs:reduce(lambda a,r:a*(X-r),rs,one)
    integral=lambda f:P([0]+[int(a)*inv(i+1) for i,a in enumerate(f)])
    roots=(tuple(r for r in range(p) if int(P(D)(r))==0) if direct else
           tuple(sorted(int(a) for a,k in P(D).roots() if k==1)))
    assert len(roots)==6 and not ({0,1}&set(roots)) and {(1-r)%p for r in roots}==set(roots)
    assert P(D)==429*hull(roots)
    nodes=(0,)+roots+(1,)
    def lag(xs,x):return hull(z for z in xs if z!=x)*inv(prod(x-z for z in xs if z!=x))
    def vinv(xs):
        return M([[pow(t,k,p) for k in range(len(xs))] for t in xs]).inv()
    def interp(rs,ys):
        if direct:
            c=vinv(rs)*M([[int(y)] for y in ys])
            return P([int(c[i,0]) for i in range(len(rs))])
        return sum((int(v)*hull(r for r in rs if r!=d)*inv(prod(d-r for r in rs if r!=d))
                    for d,v in zip(rs,ys)),z)
    if direct:
        wmat=M([[pow(t,k,p) for t in nodes] for k in range(len(nodes))]).inv()
        wvec=wmat*M([[inv(k+1)] for k in range(len(nodes))])
        weights={d:int(wvec[i,0]) for i,d in enumerate(nodes)}
    else:
        weights={r:int(integral(hull(x for x in nodes if x!=r))(1))*
                 inv(prod(r-x for x in nodes if x!=r))%p for r in nodes}
    def det_elim(A):
        A=[r[:] for r in A]
        n=len(A);out=1
        for i in range(n):
            j=next((j for j in range(i,n) if A[j][i]%p),None)
            if j is None:return 0
            if j!=i:A[i],A[j]=A[j],A[i];out=-out
            c=A[i][i]%p;ci=inv(c)
            out=out*c%p
            for j in range(i+1,n):
                q=A[j][i]*ci%p
                if q:
                    for k in range(i+1,n):A[j][k]=(A[j][k]-q*A[i][k])%p
                    A[j][i]=0
        return out
    pairs=tuple(combinations(range(4),2))
    ident=M([[int(a==b) for b in range(6)] for a in range(6)])
    zero=0*ident
    def lin(cs,ms):
        return sum((int(c)*m for c,m in zip(cs,ms)),zero)
    def compound(c):
        if direct:
            basis=[[int(i==j) for i in range(4)] for j in range(4)]
            cols=[[c[i][j] for i in range(4)] for j in range(4)]
            def wedge(v,w):return [v[i]*w[j]-v[j]*w[i] for i,j in pairs]
            s=[tuple(x+y for x,y in zip(wedge(cols[k],basis[l]),wedge(basis[k],cols[l]))) for k,l in pairs]
            u=[wedge(cols[k],cols[l]) for k,l in pairs]
            return M([list(r) for r in zip(*s)]),M([list(r) for r in zip(*u)])
        return (
             M([[c[i][k]*(j==l)-c[j][k]*(i==l)+(i==k)*c[j][l]-(j==k)*c[i][l]
                 for k,l in pairs] for i,j in pairs]),
             M([[c[i][k]*c[j][l]-c[i][l]*c[j][k] for k,l in pairs] for i,j in pairs]))
    H8=P([sum((-1)**(n-k)*comb(n,k)*comb(n+k,k) for n in (6,7) if k<=n) for k in range(8)])
    H=sha256(); prods=[1]*4; count=0
    def rem_col(f,g,i):
        r=f*(X**i)%g
        return [int(r[k]) for k in range(4)]
    for a in roots:
        rs=tuple(d for d in roots if d!=a)
        P5=hull(rs);T=integral(X*P5);V=integral((1-X)*P5);S=int(V(1))-V
        fv=[-weights[d]*int(P5.derivative()(d))*int(T(d))*int(S(d))%p for d in rs]
        if direct:
            assert all(int(P5.derivative()(d))==prod(d-r for r in rs if r!=d)%p for d in rs)
        F=interp(rs,fv)
        assert F.degree()==4 and all(fv) and int(T(a))!=0 and int(P5(a))!=0 and int(H8(a))!=0
        Fm=inv(F[4])*F
        C=[[0]*4 for _ in range(4)]
        for i in range(3):C[i+1][i]=1
        for i in range(4):C[i][3]=-int(Fm[i])
        Sop,Pop=compound(C); assert Sop*Pop==Pop*Sop
        A1=int(Fm[3])*ident+Sop
        A0=int(Fm[2])*ident+Sop*A1-Pop
        def synth(x):
            return P([int(P(list(F)[i+1:])(x)) for i in range(4)])
        for tau in rs:
            dd=tuple(d for d in rs if d!=tau)
            vals=[int(T(d))*inv(d*(d-a)*int(F(d)))%p for d in dd]
            G=interp(dd,vals)
            e4=int(G[3]);assert e4
            ph=[int(H8(d))*inv(T(d))%p for d in dd]
            J=interp(dd,ph)
            hc0=int(J[3]);hc1=int(interp(dd,[d*x%p for d,x in zip(dd,ph)])[3])
            e8=int(J[2]) or int(J[3]); assert e8
            e7=sum(int(F[i])*hc1**i*hc0**(4-i) for i in range(5))%p;assert e7
            if direct:
                xs=(0,a)+dd
                def five(t):
                    px=interp(xs,[0,0]+[(d-t)*int(T(d))*inv(F(d))%p for d in dd])
                    Ip=integral(px)
                    return int(interp(dd,[int(synth(d)(t))*int(Ip(d))*inv(T(d))%p for d in dd])[3])
                ts=(7,8,9,10,11)
                E5=interp(ts,[five(t) for t in ts])
                assert all(int(E5(t))==five(t) for t in (0,1,12,13,14))
                assert M([list(v) for v in zip(*(rem_col(E5,F,i) for i in range(4)))]).rank()==4
            else:
                p0=integral(X*(X-a)*interp(dd,[d*v for d,v in zip(dd,vals)]))
                p1=integral(X*(X-a)*G)
                E5=sum((int(lag(dd,d)[3])*inv(T(d))*P([int(p0(d)),-int(p1(d))])*synth(d) for d in dd),z)
                assert F.gcd(E5).degree()==0
            As={d:d*d*ident+d*A1+A0 for d in dd}
            Bs={d:d*d*ident-d*Sop+Pop for d in rs}
            if direct:
                xs=(0,)+rs
                Vi=vinv(xs); Wi=vinv(dd)
                tt=(7,8,9,10,11); Zi=vinv(tt)
                def eval_g(xi):
                    samples=[zero]+[
                        (int(T(d))*inv(F(d))*prod(r-xi for r in rs if r!=d)%p)*Bs[d]
                        for d in rs]
                    px=[lin([int(Vi[i,j]) for j in range(6)],samples) for i in range(6)]
                    Y=[As[d]*lin([pow(d,j+1,p)*inv(j+1)%p for j in range(6)],px)*inv(T(d))
                       for d in dd]
                    return tuple(lin([int(Wi[i,j]) for j in range(4)],Y) for i in (2,3))
                rr=[eval_g(t) for t in tt]
                Gate=[[lin([int(Zi[i,j]) for j in range(5)],[u[k] for u in rr]) for i in range(5)]
                       for k in range(2)]
                for t in (0,1,12,13,14):
                    assert tuple(lin([pow(t,i,p) for i in range(5)],G) for G in Gate)==eval_g(t)
            else:
                Gate=[]
                for grade in (2,3):
                    coef=[zero for _ in range(5)]
                    for d in dd:
                        for t in rs:
                            Ip=integral(X*lag(rs,t))
                            vanish=hull(q for q in rs if q!=t)
                            fac=int(lag(dd,d)[grade])*inv(T(d))*int(Ip(d))*int(T(t))*inv(F(t))*inv(t)%p
                            mat=fac*(As[d]*Bs[t])
                            coef=[c+int(vanish[i])*mat for i,c in enumerate(coef)]
                    Gate.append(coef)
            def block_coeff(i,j):
                a,b=(i-j,0) if j<4 else (i-j+4,1)
                return Gate[b][a] if 0<=a<=4 else zero
            blocks=[[int(block_coeff(i//6,j//6)[i%6,j%6]) for j in range(48)] for i in range(48)]
            dn=det_elim(blocks) if direct else int(M(blocks).det())
            assert dn!=0,(p,a,tau)
            prods=[u*v%p for u,v in zip(prods,(e4,dn,e7,e8))]; count+=1
            freeze=tuple(tuple(tuple(int(G[i][u,v]) for u in range(6) for v in range(6))
                                       for i in range(5)) for G in Gate)
            H.update((repr((a,tau,tuple(map(int,F)),e4,tuple(map(int,E5)),dn,e7,e8,freeze))+"\n").encode())
    assert count==30
    print(p,"all 30 fixed (a,theta), j=4,5,6,7,8; j4/j6/j7/j8 products",
          prods,"gate stream sha256",H.hexdigest())
