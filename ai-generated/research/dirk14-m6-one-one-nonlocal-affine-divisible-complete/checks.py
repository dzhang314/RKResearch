#!/usr/bin/env python3
"""Exact independent terminal tests for both true proper marks and every exterior count."""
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
    H=sha256(); products=[1]*7; count=0
    def hom(F,n,d):return sum(int(F[i])*n**i*d**(4-i) for i in range(5))%p
    def determinant(b):return det_elim(b) if direct else int(M(b).det())
    def matrix_rows(A):return [[int(A[i,j]) for j in range(6)] for i in range(6)]
    for a in roots:
        rs=tuple(r for r in roots if r!=a); P5=hull(rs)
        T=integral(X*P5); V=integral((1-X)*P5);S=int(V(1))-V
        fv=[-weights[d]*int(P5.derivative()(d))*int(T(d))*int(S(d))%p for d in rs]
        F=interp(rs,fv)
        assert F.degree()==4 and all(fv) and int(H8(a)) and int(T(a)) and int(P5(a))
        if direct:
            assert all(int(P5.derivative()(d))==prod(d-r for r in rs if r!=d)%p for d in rs)
        Fm=inv(F[4])*F
        C=[[0]*4 for _ in range(4)]
        for i in range(3):C[i+1][i]=1
        for i in range(4):C[i][3]=-int(Fm[i])
        S1,U1=compound(C); assert S1*U1==U1*S1
        A1=int(Fm[3])*ident+S1; A0=int(Fm[2])*ident+S1*A1-U1
        Aa=lambda x:x*x*ident+x*A1+A0
        Bb=lambda x:x*x*ident-x*S1+U1
        for theta in rs:
            for nu in rs:
                if nu==theta:continue
                ds=tuple(r for r in rs if r not in (theta,nu))
                th=ds+(theta,)
                ns=ds+(nu,)
                def G(t):return int(T(t))*inv(t*(t-a)*int(F(t)))%p
                def K(t):return int(H8(t))*inv(T(t))%p
                e3=int(interp(ds,[G(r) for r in ds])[2])
                e4=hom(F,int(interp(th,[r*G(r) for r in th])[3]),int(interp(th,[G(r) for r in th])[3]))
                Hh=interp(ns,[K(r) for r in ns])
                e6=hom(F,int(interp(ns,[r*K(r) for r in ns])[3]),int(Hh[3]))
                e7=int(Hh[2]) or int(Hh[3])
                Q=(X-nu)*hull(ds); J=integral(X*Q)
                if direct:
                    Wi=vinv(th); ss=[int(J(d))*inv(T(d))*Aa(d) for d in th]
                    late_ops=[lin([int(Wi[i,k]) for k in range(4)],ss) for i in (2,3)]
                else:
                    late_ops=[sum((int(lag(th,d)[i])*int(J(d))*inv(T(d))%p*Aa(d) for d in th),zero)
                              for i in (2,3)]
                late=0
                for c in range(7):
                    late=determinant(matrix_rows(late_ops[0]+c*late_ops[1]))
                    if late:break
                res=[]; gate_dig=[]
                for u in (theta,nu):
                    vv=ds+(u,)
                    if direct:
                        xs=(0,nu)+th; Vi=vinv(xs); Wi=vinv(vv)
                        zs=(7,8,9,10); Zi=vinv(zs)
                        def e_gate(xi):
                            sam=[zero,zero]+[
                                ((d-nu)*int(T(d))*inv(F(d))*prod(r-xi for r in th if r!=d)%p)*Bb(d)
                                for d in th]
                            px=[lin([int(Vi[i,j]) for j in range(6)],sam) for i in range(6)]
                            qv=[Aa(d)*lin([pow(d,j+1,p)*inv(j+1)%p for j in range(6)],px)*inv(T(d)) for d in vv]
                            return tuple(lin([int(Wi[i,j]) for j in range(4)],qv) for i in (2,3))
                        zz=[e_gate(t) for t in zs]
                        gates=[[lin([int(Zi[i,j]) for j in range(4)],[v[g] for v in zz]) for i in range(4)]
                               for g in range(2)]
                        for t in (0,1,11,12,13):
                            assert tuple(lin([pow(t,i,p) for i in range(4)],G) for G in gates)==e_gate(t)
                    else:
                        gates=[]
                        for g in (2,3):
                            co=[zero for _ in range(4)]
                            for d in vv:
                                for t in th:
                                    IP=integral(X*(X-nu)*lag(th,t))
                                    v=-hull(r for r in th if r!=t)
                                    fac=int(lag(vv,d)[g])*inv(T(d))*int(IP(d))*int(T(t))*inv(F(t))*inv(t)%p
                                    mat=fac*(Aa(d)*Bb(t))
                                    co=[old+int(v[i])*mat for i,old in enumerate(co)]
                            gates.append(co)
                    def blk(i,j):
                        k,b=(i-j,0) if j<3 else (i-j+3,1)
                        return gates[b][k] if 0<=k<=3 else zero
                    res.append(determinant([[int(blk(i//6,j//6)[i%6,j%6]) for j in range(36)] for i in range(36)]))
                    gate_dig.append(tuple(tuple(tuple(int(G[i][a,b]) for a in range(6) for b in range(6))
                                                for i in range(4)) for G in gates))
                row=(e3,e4,*res,late,e6,e7)
                assert all(row),(p,a,theta,nu,row)
                products=[x*y%p for x,y in zip(products,row)]; count+=1
                H.update((repr((a,theta,nu,tuple(map(int,F)),row,c,gate_dig))+"\n").encode())
    assert count==120
    print(p,"120 actual (a,theta,nu), j3,j4,j5-theta,j5-nu,j5-late,j6,j7",
          products,"gate stream sha256",H.hexdigest())
