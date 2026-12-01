#!/usr/bin/env python3
"""RRA initial proper mark repeated seventh; distinct marked and regular fourth replays."""
from hashlib import sha256
from itertools import permutations
from math import isqrt
from flint import nmod_poly,fq_default_poly_ctx,fmpz_mod_poly_ctx,nmod_mat
from sys import argv

assert len(argv)==3 and argv[1] in ("fast","direct") and argv[2] in ("both","marked","regular")
direct=argv[1]=="direct"
branches=("marked","regular") if argv[2]=="both" else (argv[2],)
D=(1,-27,225,-825,1485,-1287,429)
for p in (202751,202987):
    assert p>116 and 429%p and all(p%i for i in range(2,isqrt(p)+1))
    P=lambda a=():nmod_poly(list(a),p)
    X,O,Z=P((0,1)),P((1,)),P()
    inv=lambda t:pow(int(t)%p,-1,p)
    def divex(a,b):
        q,r=divmod(a,b)
        assert r.is_zero()
        return q
    def I(f):return P([0]+[int(v)*inv(i+1) for i,v in enumerate(f)])
    def fit(ts,ys):
        out=Z
        for t,w in zip(ts,ys):
            z=O
            for h in ts:
                if h!=t:z*=(X-h)*inv(t-h)
            out+=z*w
        assert [int(out(u)) for u in ts]==ys
        if direct:
            d=list(ys)
            for j in range(1,len(ts)):
                for i in range(len(ts)-1,j-1,-1):d[i]=(d[i]-d[i-1])*inv(ts[i]-ts[i-j])%p
            u=Z
            for t,w in reversed(tuple(zip(ts,d))):u=u*(X-t)+w
            assert u==out
        return out
    def pol(c):
        c=list(c)
        while c and c[-1].is_zero():c.pop()
        return c
    def prod(a,b):
        if not a or not b:return []
        c=[Z]*(len(a)+len(b)-1)
        for i,u in enumerate(a):
            for j,v in enumerate(b):c[i+j]=c[i+j]+u*v
        return pol(c)
    def add(a,b,sgn=1):return pol((a[i] if i<len(a) else Z)+sgn*(b[i] if i<len(b) else Z) for i in range(max(len(a),len(b))))
    def value(a,t):
        out=Z
        for u in reversed(a):out=out*t+u
        return out
    Dp=P(D)
    dD=Dp.derivative()
    grid=tuple(t for t in range(p) if int(Dp(t))==0)
    assert len(grid)==6 and 0 not in grid and 1 not in grid and {(1-t)%p for t in grid}==set(grid)
    rec=429*O
    for t in grid:rec*=X-t
    assert rec==Dp
    C={};beta={};card={}
    for t in grid:
        q=divex(Dp,X-t)
        assert int(dD(t))
        C[t]=t*(t-1)*inv(I(X*(X-1)*q)(1))%p
        beta[t]=inv(C[t]*int(dD(t)))%p
        card[t]=X*q*inv(t*int(dD(t)))
        assert all(int(card[t](d))==int(t==d) for d in (0,)+grid)
    H=1+X*X-4*X
    G=-X*(1+X)
    M=5*X*X-14*X+5
    K=(X+1)**2*(2*X-1)*M
    coll=(X-1)*(X-2)
    guard=X*(X-1)*(X+1)*(X-2)*(2*X-1)*H*M
    assert X*H-G==X*coll and H-G==(X-1)*(2*X-1)
    def hom(f,A,B,n):
        return sum((int(f[i])*A**i*B**(n-i) for i in range(n+1)),Z)
    def tdiv(f,g):
        q=[Z]*max(0,len(f)-len(g)+1)
        while f and len(f)>=len(g):
            j=len(f)-len(g)
            u=divex(f[-1],g[-1]);q[j]=u
            f=add(f,[Z]*j+[c*u for c in g],-1)
        assert not f
        return pol(q)

    n=112
    if direct and "regular" in branches:
        vandinv=nmod_mat([[pow(t,j,p) for j in range(n+1)] for t in range(n+1)],p).inv()
    def resultant(A,B):
        m,k=len(A)-1,len(B)-1
        assert (m,k)==(2,6)
        assert k*max(c.degree() for c in A)+m*max(c.degree() for c in B)<=n
        def ev(r):
            a=[int(u(r)) for u in A];b=[int(u(r)) for u in B]
            if not direct and a[-1] and b[-1]:return int(P(a).resultant(P(b)))
            cols=[([0]*j+a[::-1]+[0]*(k-1-j)) for j in range(k)]
            cols+=[([0]*j+b[::-1]+[0]*(m-1-j)) for j in range(m)]
            return int(nmod_mat(cols,p).det())
        vals=[ev(r) for r in range(n+1)]
        if direct:
            z=vandinv*nmod_mat([[v] for v in vals],p)
            out=P([int(z[j,0]) for j in range(n+1)])
        else:
            out,bas=Z,O
            for j in range(n+1):
                out+=bas*vals[0]
                bas=bas*(X-j)*inv(j+1)
                vals=[(u-v)%p for u,v in zip(vals[1:],vals)]
        assert out.degree()==n and all(int(out(x))==ev(x) for x in range(n+1,n+5))
        return out

    sums={k:sha256() for k in branches}
    counts={k:0 for k in branches}
    guards=0
    for z,s in permutations(grid,2):
        u,y=z,s
        missing=tuple(t for t in grid if t not in (z,s))
        W,Xi=O,O
        for t in missing:
            W*=X-t
            Xi*=X-(t*inv(z)%p)
        J=I(card[(1-u)%p])
        vals=[C[t]*inv(J(1-t))%p for t in missing]
        q=fit(missing,vals)
        lam=int(q[3]);assert q.degree()==3 and lam
        g=-(1+X);A=z*H
        wa=hom(Xi,H,G,4);wb=hom(Xi,H,g,4)
        v1G=divex((2-X)*wa-X*(2*X-1)*wb,X-1)
        v1=G*v1G
        v0=divex(-X*z*H*((2-X)*wa-(2*X-1)*wb),X-1)
        UA=-(2*X-1)*(2-X)*z*H**5*inv(12)
        ea=(2-X)*hom(q,A,G,3);eb=(2*X-1)*hom(q,A,g,3)
        d=divex(ea-eb,X-1)
        L0=-z*H*(d-eb)+z**4*lam*v1G
        L1=G*d
        assert max(L0.degree(),L1.degree())<=8
        atL=L0+z*H*d
        R0=-H*G*inv(z**3)*ea
        w0=atL*R0-lam*d*v1*z*H
        B=add(prod(prod([v0,v1],[L0,L1]),[P([int(w)]) for w in q]),
              prod([w0,lam*L1*v1],[P([int(w)]) for w in W]),-1)
        assert len(B)==5 and max(t.degree() for t in B)<=19
        assert all((t%(X**2*(X+1))).is_zero() for t in B)
        assert sum((w*A**i*G**(4-i) for i,w in enumerate(B)),Z).is_zero()
        assert sum((w*A**i*g**(4-i) for i,w in enumerate(B)),Z).is_zero()
        B=[divex(c,X*(X+1)) for c in B]
        Ly=divex(L0+y*L1,X*(X+1))
        cy=y*inv(429*beta[u])%p
        N=-UA*cy*Ly
        J1=sum((w*((pow(u,i+3,p)*inv(i+3)-u*pow(u,i+2,p)*inv(i+2))%p)
                for i,w in enumerate(B)),Z)
        assert max(c.degree() for c in B)<=17 and N.degree()<=18 and J1.degree()<=17
        if direct:
            J0=int(I(X*(X-u)*W)(u));assert J0 and int(W(y))
            assert int(W(y))*J1==value(B,P([y]))*J0-cy*(v0+y*v1)*Ly
        # Unscaled physical polynomial read H0^2 F E4; no dynamic
        # clock substitution or pole evaluation at the actual marked fourth.
        H0=X*(X+1)**2
        p3=[Z,z*z*H**2,z*H*(X+1)**2,H0]
        p4=prod(p3,[-z*O,O])
        integ=lambda f:[Z]+[c*inv(i+1) for i,c in enumerate(f)]
        ph=integ(p3);g4=integ(p4)
        F=5*(2-X)*(2*X-1)
        el=[-z*H,-6*(X-1)**2]
        fl=add(el,[F*z],-1)
        e0=[F*c for c in add(prod(p4,integ(ph)),prod(ph,g4),-1)]
        e1=[H0*w for w in add(add([-c for c in prod(p4,add([Z,F],el,-1))],[F*c for c in g4]),prod(ph,fl))]
        e2=[-H0*H0*c for c in fl]
        assert all(max(k.degree() for k in q0)<=j for q0,j in zip((e0,e1,e2),(10,9,8)))
        parameters={}
        if "marked" in branches:
            cy0=(G*y-A)*(g*y-A)
            assert cy0.degree()==4 and cy0.gcd(guard).degree()==0
            force=value(e0,P([y]))*J1**2+value(e1,P([y]))*N*J1+value(e2,P([y]))*N*N
            assert force.degree()==44
            parameters["marked"]=divex(force,X**2*(X-2)*(2*X-1)*cy0**2)
        if "regular" in branches:
            old=prod([-A,G],[-A,g])
            B2=[divex(w,X) for w in tdiv(B,old)]
            U=[UA*int(w) for w in W]
            V=[v0,v1]
            E=add(add(prod(e0,prod(V,V)),prod(e1,prod(U,V))),prod(e2,prod(U,U)))
            E4=[divex(w,X**2*(X-2)*(2*X-1)) for w in tdiv(E,prod(old,old))]
            assert len(B2)==3 and max(w.degree() for w in B2)==12
            assert len(E4)==7 and max(w.degree() for w in E4)==20
            removed=O
            for d0 in missing:
                Xd=divex(Xi,X-(d0*inv(z)%p))
                Dd=divex((2*X-1)*hom(Xd,H,g,3)-(2-X)*hom(Xd,H,G,3),X-1)
                assert Dd.degree()==6
                oldd=(G*d0-A)*(g*d0-A)
                assert v0+d0*v1==X*inv(z)*oldd*Dd
                dx=value([i*B2[i] for i in range(1,len(B2))],P([d0]))
                assert Dd.gcd(guard*oldd*dx*Dd.derivative()*removed).degree()==0
                assert (value(B2,P([d0]))%Dd).is_zero()
                assert (value(E4,P([d0]))%Dd**2).is_zero()
                removed*=Dd
                guards+=1
            assert removed.degree()==24
            parameters["regular"]=divex(resultant(B2,E4),removed**2)
        bad=guard*v1*wa*wb*J1*N*B[-1]*B[0]*value(B,P([u]))*value(B,P([y]))
        for name,E in parameters.items():
            expected=32 if name=="marked" else 64
            assert E.degree()==expected and E.gcd(bad).degree()==0
            sums[name].update((str(z)+","+str(s)+":"+repr(tuple(map(int,E)))+"\n").encode())
            lead,parts=E.factor()
            assert int(lead)==int(E[expected])
            rec=P([int(lead)]);case=0
            md=fmpz_mod_poly_ctx(p)
            for f,k in parts:
                assert k>=1 and int(f[f.degree()])==1
                rec*=f**k
                mod=md([int(t) for t in f]);assert mod.is_irreducible()
                Kp=fq_default_poly_ctx(modulus=mod)
                assert [int(t) for t in Kp.base_field().modulus()]==[int(t) for t in f]
                t,one,zero=Kp([0,1]),Kp([1])[0],Kp([])[0]
                r=Kp.base_field().gen()
                rd=lambda a:Kp([int(w) for w in a])(r)
                assert rd(E)==zero and rd(bad)!=zero
                BV=Kp([rd(w) for w in B])
                WV=Kp([int(w) for w in W])
                th=-rd(v0)/rd(v1)
                kap=rd(UA)/rd(v1)
                assert kap!=zero and BV.degree()==4 and BV(0)*BV(u)*BV(y)*BV(th)!=zero
                assert BV.gcd(WV).degree()==0
                IV=lambda q:Kp([0]+[w/(one*(i+1)) for i,w in enumerate(q)])
                j1=IV(t*(t-u)*BV)(u)
                assert j1==rd(J1) and j1!=zero
                wy=rd(N)/j1
                assert wy!=zero
                a=z*rd(H)/rd(G);b=z*rd(H)/rd(g)
                assert a!=b and all(q!=zero and WV(q)!=zero and q!=u and q!=y for q in (a,b))
                assert BV(a)==BV(b)==zero
                p3=t*(t-a)*(t-b)
                phi=IV(p3)
                assert all(phi(q)!=zero and phi(q)*(q-th)==kap*WV(q) for q in (a,b))
                k1=IV(t*p3)
                sl=(k1(b)/phi(b)-k1(a)/phi(a))/(b-a)
                ell=Kp([k1(a)/phi(a)-a*sl,sl])
                assert phi(z)*ell(z)==k1(z)
                p4=t*(t-a)*(t-b)*(t-z)
                def fourth_read(x,rr):
                    return p4(x)*(IV(phi)(x)-rr*(x-ell(x)))+(rr-phi(x))*(IV(p4)(x)-rr*(ell(x)-z))
                if name=="marked":
                    assert fourth_read(y,wy)==zero
                else:
                    A2=Kp([rd(q) for q in B2]);Z6=Kp([rd(q) for q in E4])
                    assert A2.degree()==2 and Z6.degree()==6
                    comm=A2.gcd(Z6)
                    assert comm.degree()==1 and comm[1]!=zero
                    m=-comm[0]/comm[1]
                    assert m!=th and BV(m)==zero and WV(m)!=zero
                    assert all(m!=q for q in (a,b,one*u,one*y,zero))
                    assert fourth_read(m,kap*WV(m)/(m-th))==zero
                JJ=(t-u)*(t-y)
                def quotient(N0,D0):
                    if not direct:
                        c,v,_=D0.xgcd(BV)
                        assert c.degree()==0 and c[0]!=zero
                        out=(N0*(v/c[0]))%BV
                    else:
                        cols=[(D0*t**j)%BV for j in range(4)]
                        rhs=N0%BV
                        L=[[c[i] for c in cols]+[rhs[i]] for i in range(4)]
                        for i in range(4):
                            j=next(j for j in range(i,4) if L[j][i]!=zero)
                            L[i],L[j]=L[j],L[i]
                            h=L[i][i]
                            L[i]=[w/h for w in L[i]]
                            for j in range(4):
                                if j!=i:
                                    h=L[j][i]
                                    L[j]=[x-h*y for x,y in zip(L[j],L[i])]
                        out=Kp([row[4] for row in L])
                    assert out.degree()<=3 and ((out*D0-N0)%BV).is_zero()
                    return out
                for den in (t*(t-th),t):
                    pp=t*JJ*quotient(kap*WV,den)
                    IP=IV(pp)
                    assert IP(u)==zero
                    dif,rem=divmod(IP,t-u)
                    assert rem.is_zero()
                    wf=quotient((t-th)*dif,kap*WV)
                    assert IP(y)-(y-u)*wy*wf(y)!=zero
                case+=f.degree()*k
            assert rec==E and case==expected
            counts[name]+=case
    if "regular" in branches:assert guards==120
    for name in branches:
        cnt=960 if name=="marked" else 1920
        assert counts[name]==cnt
        print(p,name,"fourth",sums[name].hexdigest(),str(cnt),"complete phases; both true quartic reads fail")
