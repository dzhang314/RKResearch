#!/usr/bin/env python3
"""True opposite H7 hull, scale compatibility and original proper-seventh quartics."""
from collections import Counter
from hashlib import sha256
from itertools import permutations
from math import isqrt
from sys import argv
from flint import nmod_poly,nmod_mat,fmpz_mod_poly_ctx,fq_default_poly_ctx

assert len(argv)==2 and argv[1] in ("fast","direct")
direct=argv[1]=="direct"
D0=(1,-27,225,-825,1485,-1287,429)
S4=tuple((t,(-1)**sum(t[i]>t[j] for i in range(4) for j in range(i+1,4))) for t in permutations(range(4)))

def nzdet(rows,z,o):
    ans=o
    for i in range(len(rows)):
        j=next((j for j in range(i,len(rows)) if rows[j][i]!=z),None)
        if j is None:return z
        if j!=i:rows[i],rows[j]=rows[j],rows[i];ans=-ans
        h=rows[i][i]
        ans*=h
        for j in range(i+1,len(rows)):
            t=rows[j][i]/h
            for k in range(i+1,len(rows)):rows[j][k]-=t*rows[i][k]
    return ans

for p in (202751,202987):
    assert p>45 and 429%p and all(p%i for i in range(2,isqrt(p)+1))
    P=lambda a=():nmod_poly(list(a),p)
    rr,O,Z=P((0,1)),P((1,)),P()
    inv=lambda a:pow(int(a)%p,-1,p)
    def dx(a,b):
        q,e=divmod(a,b);assert e.is_zero()
        return q
    I=lambda f:P([0]+[int(v)*inv(i+1) for i,v in enumerate(f)])
    H=rr*rr-4*rr+1;G=-rr*(rr+1);D=-G;T=rr*rr-rr+1;M=5*rr*rr-14*rr+5
    R0=rr*rr+8*rr+1
    guard=rr*(rr-1)*(rr+1)*(rr-2)*(2*rr-1)*H*M
    content=rr*(rr+1)**2*(rr-1)*(rr-2)*(rr-inv(2))*H
    exterior=(rr+1)**6*(rr-1)**6*(rr-2)*(2*rr-1)*R0
    assert content.degree()==8 and exterior.degree()==16 and R0.gcd(guard).degree()==0
    g0=(rr-2)*(rr-1)**2*(2*rr-1)*R0
    def fit(xs,ys):
        if direct:
            cs=list(ys)
            for i in range(1,len(xs)):
                for j in range(len(xs)-1,i-1,-1):
                    cs[j]=(cs[j]-cs[j-1])*inv(xs[j]-xs[j-i])%p
            o=Z
            for c,a in reversed(tuple(zip(cs,xs))):o=o*(rr-a)+c
        else:
            o=Z
            for a,t in zip(xs,ys):
                l=O
                for c in xs:
                    if c!=a:l=l*(rr-c)*inv(a-c)
                o+=l*t
        assert all(int(o(a))==int(t) for a,t in zip(xs,ys))
        return o
    d=P(D0);dd=d.derivative()
    grid=tuple(sorted(int(x) for x,e in d.roots() if e==1));assert len(grid)==6
    assert set(grid)=={(1-t)%p for t in grid} and 0 not in grid and 1 not in grid
    rec=429*O
    for t in grid:rec*=rr-t
    assert rec==d
    C={};card={};beta={}
    for t in grid:
        q=dx(d,rr-t)
        C[t]=t*(t-1)*inv(I(rr*(rr-1)*q)(1))%p
        beta[t]=inv(C[t]*int(dd(t)))%p
        card[t]=rr*q*inv(t*int(dd(t)))
        assert all(int(card[t](j))==int(t==j) for j in (0,)+grid)
    def pol(a):
        a=list(a)
        while a and a[-1].is_zero():a.pop()
        return a
    def add(a,b,sgn=1):
        return pol((a[j] if j<len(a) else Z)+sgn*(b[j] if j<len(b) else Z) for j in range(max(len(a),len(b))))
    def sc(a,c):return pol(v*c for v in a)
    def mul(a,b):
        if not a or not b:return []
        v=[Z]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b):v[i+j]+=x*y
        return pol(v)
    def red(a,f):
        a=pol(a)
        while len(a)>4:
            d=len(a)-5;k=a[-1]
            for j,t in enumerate(f[:4]):a[d+j]-=k*t
            a.pop();a=pol(a)
        return a
    def norm(a,f):
        if not direct:
            cs=[red([Z]*j+a,f) for j in range(4)]
            cs=[v+[Z]*(4-len(v)) for v in cs]
            ans=Z
            for s,sign in S4:
                v=O
                for j,i in enumerate(s):v*=cs[j][i]
                ans+=sign*v
            return ans
        def ev(r):
            a0=[int(q(r)) for q in a];ff=[int(q(r)) for q in f]
            rows=[[ff[i-j] if 0<=i-j<=4 else 0 for j in range(3)] +
                  [a0[i-j] if 0<=i-j<=3 else 0 for j in range(4)] for i in range(7)]
            return int(nmod_mat(rows,p).det())
        tab=[ev(k) for k in range(41)]
        ans,v=Z,O
        for j in range(41):
            ans+=v*tab[0];v=v*(rr-j)*inv(j+1)
            tab=[(b-a)%p for a,b in zip(tab,tab[1:])]
        assert all(int(ans(j))==ev(j) for j in range(41,45))
        return ans
    md=fmpz_mod_poly_ctx(p)
    total=Counter();dig=sha256()
    for u,y in permutations(grid,2):
        miss=tuple(t for t in grid if t not in (u,y))
        opp=I(card[(1-u)%p])
        assert all(beta[t]*int(opp(1-t))%p==beta[u]*int(I(card[t])(u))%p for t in miss)
        q=fit(miss,[C[t]*inv(opp(1-t))%p for t in miss])
        assert q.degree()==3 and int(q[3])
        W=O
        for t in miss:W*=rr-t
        JLam=int(I(rr*(rr-u)*W)(u))
        assert JLam and int(W(y))
        la=tuple(map(int,W));qs=tuple(map(int,q));lam=qs[3]
        psi=[g0*la[0]*(rr+1)**2*inv(12),
             3*(rr-1)**2*T*la[1]*(rr+1)**2*inv(12),
             2*T*la[2]*(rr+1)**2*inv(12),3*la[3]*(rr+1)**2*inv(12),O]
        V1=[dx((2-rr)*la[j]*D**(4-j)-rr*(2*rr-1)*la[j]*(rr+1)**(4-j),rr-1) for j in range(5)]
        V0=[dx(-rr*(2-rr)*la[j]*D**(4-j)+rr*(2*rr-1)*la[j]*(rr+1)**(4-j),rr-1) for j in range(5)]
        U=sc([c*D**(3-j) for j,c in enumerate(qs)],rr-2)
        V=sc([c*(rr+1)**(3-j) for j,c in enumerate(qs)],-(2*rr-1))
        Z0=sc([c*(-1)**j*H**(3-j) for j,c in enumerate(qs)],(rr+1)*H)
        s1=add(U,V,-1)
        s2=add([Z]+add(U,sc(V,rr),-1),sc(V1,(rr-1)*lam))
        z1=add(sc(U,M),Z0,-1)
        z2=add(sc(add([Z]+U,sc(V1,lam),-1),H*M),sc(add([Z]+Z0,sc(V1,M*lam),-1),G),-1)
        raw=add(mul(s1,z2),sc(mul(s2,z1),H),-1)
        g=[dx(f,content) for f in red([dx(v,(rr-1)**2) for v in raw],psi)]
        assert len(g)==4 and all(a.degree()+2*i<=10 for i,a in enumerate(g))
        F=norm(g,psi)
        assert F.degree()==40 and F[40]!=0
        E=dx(F,exterior)
        assert E.degree()==24 and E[24]!=0 and E.gcd(guard*R0).degree()==0
        dig.update((repr((u,y,tuple(map(int,E))))+"\n").encode())
        count=Counter()
        for name,A0 in (("residual",E),("zero-scale",R0)):
            lc,parts=A0.factor();assert lc!=0
            rec=P([int(lc)])
            for f,k in parts:
                assert k==1 and int(f[f.degree()])==1
                mod=md(list(map(int,f)));assert mod.is_irreducible()
                K=fq_default_poly_ctx(modulus=mod)
                assert [int(c) for c in K.base_field().modulus()]==[int(c) for c in f]
                rec*=f
                R=K.base_field().gen()
                x,one,zero=K([0,1]),K([1])[0],K([])[0]
                ev=lambda h:K([int(t) for t in h])(R)
                dz=f.degree()
                assert ev(A0)==zero and ev(guard)!=zero
                ps=K(list(map(ev,psi)));gamma=K(list(map(ev,g)))
                assert ps.degree()==4 and gamma.degree()==3
                if name=="zero-scale":
                    assert ps(zero)==gamma(zero)==zero
                    ps,rem=divmod(ps,x);assert rem.is_zero() and ps.degree()==3
                    assert ps.gcd(gamma).degree()==0
                    if direct:
                        S=[[ps[i-j] if 0<=i-j<=3 else zero for j in range(3)] +
                           [gamma[i-j] if 0<=i-j<=3 else zero for j in range(3)] for i in range(6)]
                        assert nzdet(S,zero,one)!=zero
                    count[name]+=dz
                    continue
                gh=ps.gcd(gamma)
                assert gh.degree()==1 and gh[1]!=zero
                w=-gh[0]/gh[1]
                assert w!=zero and ps(w)==gamma(w)==zero
                slope=K(list(map(ev,V1)))(w);const=K(list(map(ev,V0)))(w)
                assert slope!=zero
                a=w/ev(D);b=a*R;z=a*ev(G)/ev(H)
                Q=K(list(map(int,q)));WV=K(list(map(int,W)))
                sites=(a,b,z)
                assert all(c not in (zero,u,y) and WV(c)!=zero for c in sites) and a!=b and b!=z and a!=z
                th=-a*const/slope
                ka=a*(R-2)*(2*R-1)*ev(D)**4/(12*slope)
                IV=lambda f:K([zero]+[c/(i+1) for i,c in enumerate(f)])
                Phi=IV(x*(x-a)*(x-b))/a**4
                assert ka!=zero and all(t!=th and Phi(t)!=zero and Phi(t)*(t-th)==ka*WV(t) for t in sites)
                ray=[(c-th)*Q(c)/WV(c) for c in sites]
                rows=[(ray[0]-ray[j],a*(ray[0]-lam)-sites[j]*(ray[j]-lam)) for j in (1,2)]
                assert rows[0][0]*rows[1][1]==rows[1][0]*rows[0][1]
                s0,s1=next((a,b) for a,b in rows if a!=zero or b!=zero)
                L=s1-x*s0
                omega=L(a)*ray[0]-lam*L[1]*a
                B=(x-th)*L*Q-(lam*L[1]*x+omega)*WV
                assert B.degree()==4 and all(B(c)==zero for c in sites)
                assert B(0)*B(u)*B(y)*B(th)!=zero and B.gcd(WV).degree()==0
                jb=IV(x*(x-u)*B)(u)
                cy=one*y/(429*beta[u])
                assert jb*L(y)!=zero and WV(y)*jb==B(y)*JLam-cy*(y-th)*L(y)
                rho=-ka*cy*L(y)/jb
                def quot(n,d):
                    if not direct:
                        h,t,_=d.xgcd(B)
                        assert h.degree()==0 and h[0]!=zero
                        r=(n*t/h[0])%B
                    else:
                        C=[(d*x**j)%B for j in range(4)]
                        n0=n%B
                        L=[[q[i] for q in C]+[n0[i]] for i in range(4)]
                        for i in range(4):
                            j=next(j for j in range(i,4) if L[j][i]!=zero)
                            L[i],L[j]=L[j],L[i]
                            h=L[i][i]
                            L[i]=[q/h for q in L[i]]
                            for j in range(4):
                                if j!=i:
                                    h=L[j][i]
                                    L[j]=[s-h*t for s,t in zip(L[j],L[i])]
                        r=K([row[4] for row in L])
                    assert r.degree()<=3 and ((r*d-n)%B).is_zero()
                    return r
                T0=(x-u)*(x-y)
                for dp in (x*(x-th),x):
                    P0=x*T0*quot(ka*WV,dp)
                    assert P0.degree()<=6
                    IP=IV(P0)
                    assert IP(u)==zero
                    Vv,rem=divmod(IP,x-u);assert rem.is_zero()
                    Wv=quot((x-th)*Vv,ka*WV)
                    assert IP(y)-(y-u)*rho*Wv(y)!=zero
                    count["quartic"]+=dz
                count[name]+=dz
            assert rec==A0
        assert count=={"residual":24,"quartic":48,"zero-scale":2}
        total.update(count)
    assert total=={"residual":720,"quartic":1440,"zero-scale":60}
    print(p,"30 full degree-40 norms, 30 guarded degree-24 quotients",dig.hexdigest())
    print(p,"60 genuine nonzero-scale complements (3,3) reject")
    print(p,"720 chronological H7/Fubini phases; all 1440 actual quartic reads reject")
