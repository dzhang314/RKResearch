#!/usr/bin/env python3
"""Exact independent fixed tests for the original nonlocal affine coprime branch."""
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
    H=sha256(); products=[1]*4;count=0
    def determinant(b):return det_elim(b) if direct else int(M(b).det())
    def hom(F,n,d):return sum(int(F[i])*n**i*d**(4-i) for i in range(5))%p
    def remcol(q,F,i):
        v=q*X**i%F
        return [int(v[j]) for j in range(4)]
    def unit(q,F):
        if direct:
            return M([list(r) for r in zip(*(remcol(q,F,i) for i in range(4)))]).rank()==4
        return F.gcd(q).degree()==0
    def matmul(g,h):
        ans=[zero for _ in range(9)]
        for i,t in enumerate(g):
            for j,v in enumerate(h):ans[i+j]+=t*v
        return ans
    for a in roots:
        rs=tuple(d for d in roots if d!=a)
        P5=hull(rs);T=integral(X*P5);V=integral((1-X)*P5);S=int(V(1))-V
        fv=[-weights[d]*int(P5.derivative()(d))*int(T(d))*int(S(d))%p for d in rs]
        F=interp(rs,fv)
        assert F.degree()==4 and all(fv) and int(H8(a)) and int(T(a)) and int(P5(a))
        if direct:
            assert all(int(P5.derivative()(d))==prod(d-r for r in rs if r!=d)%p for d in rs)
        G=[int(T(d))*inv(d*(d-a)*int(F(d)))%p for d in rs]
        ps=[interp(rs,[pow(d,i,p)*g%p for d,g in zip(rs,G)]) for i in range(3)]
        U0,U1,U2=[int(q[4]) for q in ps]
        det4=(int(ps[0][3])*U1-int(ps[1][3])*U0)%p
        assert det4
        d0=P([-U1,U0]);d1=P([-U2,U1])
        assert unit(d0,F)
        def synth(d):return P([int(P(list(F)[i+1:])(d)) for i in range(4)])
        if direct:
            def five(t):
                vals=[((int(d0(t))*d-int(d1(t)))*(d-t)*int(T(d))*inv(F(d)))%p for d in rs]
                pp=interp((0,a)+rs,[0,0]+vals)
                assert pp.degree()<=5
                I=integral(pp)
                return int(interp(rs,[int(synth(d)(t))*int(I(d))*inv(T(d))%p for d in rs])[4])
            ts=(7,8,9,10,11,12)
            E5=interp(ts,[five(t) for t in ts])
            assert all(int(E5(t))==five(t) for t in (0,1,13,14,15))
        else:
            B=[X*d1,-(X*d0+d1),d0]
            Cpx=[sum((int(ps[j][i])*B[j] for j in range(3)),z) for i in range(5)]
            assert Cpx[4].is_zero()
            Cpx=[(Cpx[i-2] if 0<=i-2<5 else z)-a*(Cpx[i-1] if 0<=i-1<5 else z)
                 for i in range(6)]
            E5=z
            for d in rs:
                qv=sum((pow(d,i+1,p)*inv(i+1)*v for i,v in enumerate(Cpx)),z)
                E5+=int(lag(rs,d)[4])*inv(T(d))*qv*synth(d)
        assert unit(E5,F)
        Fm=inv(F[4])*F
        C=[[0]*4 for _ in range(4)]
        for i in range(3):C[i+1][i]=1
        for i in range(4):C[i][3]=-int(Fm[i])
        Sop,Pop=compound(C);assert Sop*Pop==Pop*Sop
        A1=int(Fm[3])*ident+Sop;A0=int(Fm[2])*ident+Sop*A1-Pop
        Aa=lambda x:x*x*ident+x*A1+A0
        Bb=lambda x:x*x*ident-x*Sop+Pop
        def divid(g):
            gg=list(g); out=[zero for _ in range(4)]
            for i in range(8,4,-1):
                c=gg[i];out[i-5]=c
                gg=[v-(int(P5[k-i+5])*c if 0<=k-i+5<=5 else zero) for k,v in enumerate(gg)]
            assert all(e==zero for e in gg)
            return out
        for theta in rs:
            dd=tuple(d for d in rs if d!=theta)
            vals=[int(H8(d))*inv(T(d))%p for d in dd]
            hh=interp(dd,vals)
            h8=int(hh[2]) or int(hh[3]); assert h8
            h7=hom(F,int(interp(dd,[d*v for d,v in zip(dd,vals)])[3]),int(hh[3]));assert h7
            if direct:
                Wi=vinv(dd);Vi=vinv((0,)+rs)
                zp=(7,8,9,10);Zi=vinv(zp)
                def raw_quot(xi):
                    def eval_at(nu):
                        vals=[zero]+[
                            ((d-nu)*int(T(d))*inv(F(d))*prod(r-xi for r in rs if r!=d)%p)*Bb(d)
                            for d in rs]
                        pp=[lin([int(Vi[k,j]) for j in range(6)],vals) for k in range(6)]
                        out=[]
                        for k,degree in ((1,2),(1,3),(2,3)):
                            Y=[Aa(d)*lin([pow(d,i+k,p)*inv(prod(i+t for t in range(1,k+1)))%p
                                           for i in range(6)],pp)*inv(T(d)) for d in dd]
                            out.append(lin([int(Wi[degree,j]) for j in range(4)],Y))
                        return out
                    zer=eval_at(0); sl=[s-t for s,t in zip(eval_at(1),zer)]
                    scal=inv(P5(xi))
                    return tuple(scal*(zer[i]*sl[j]-sl[i]*zer[j]) for i,j in combinations(range(3),2))
                psq=[raw_quot(t) for t in zp]
                minors=[[lin([int(Zi[i,j]) for j in range(4)],[row[k] for row in psq]) for i in range(4)]
                        for k in range(3)]
                for v in (0,1,11,12,13):
                    assert tuple(lin([pow(v,i,p) for i in range(4)],G) for G in minors)==raw_quot(v)
            else:
                gates=[]
                for k,degree in ((1,2),(1,3),(2,3)):
                    c0=[zero for _ in range(5)];c1=[zero for _ in range(5)]
                    for d in dd:
                        for t in rs:
                            ip=X*lag(rs,t)
                            for m in range(k):ip=integral(ip)
                            vanish=hull(r for r in rs if r!=t)
                            scale=int(lag(dd,d)[degree])*inv(T(d))*int(ip(d))*int(T(t))*inv(F(t))*inv(t)%p
                            mat=scale*(Aa(d)*Bb(t))
                            c0=[v+t*int(vanish[i])*mat for i,v in enumerate(c0)]
                            c1=[v-int(vanish[i])*mat for i,v in enumerate(c1)]
                    gates.append((c0,c1))
                minors=[]
                for i,j in combinations(range(3),2):
                    m1=matmul(gates[i][0],gates[j][1]);m2=matmul(gates[i][1],gates[j][0])
                    minors.append(divid([u-v for u,v in zip(m1,m2)]))
            def test(g,h):
                def f(i,j):
                    k,b=(i-j,0) if j<3 else (i-j+3,1)
                    return (g,h)[b][k] if 0<=k<=3 else zero
                blocks=[[int(f(i//6,j//6)[i%6,j%6]) for j in range(36)] for i in range(36)]
                return det_elim(blocks) if direct else int(M(blocks).det())
            res=0;use=None
            for ca in range(4):
                for cb in range(4):
                    poly_g=[g+ca*t for g,t in zip(minors[0],minors[2])]
                    poly_h=[g+cb*t for g,t in zip(minors[1],minors[2])]
                    res=test(poly_g,poly_h)
                    if res:
                        use=(ca,cb)
                        break
                if res:break
            assert res,(p,a,theta)
            products=[u*v%p for u,v in zip(products,(det4,res,h7,h8))]
            mats=tuple(tuple(tuple(int(G[i][u,v]) for u in range(6) for v in range(6))
                             for i in range(4)) for G in minors)
            H.update((repr((a,theta,tuple(map(int,F)),det4,tuple(map(int,d0)),tuple(map(int,E5)),
                            use,res,h7,h8,mats))+"\n").encode())
            count+=1
    assert count==30
    print(p,"all six cut-five and 30 actual (a,theta), j4/j6/j7/j8 products",
          products,"gate stream sha256",H.hexdigest())
