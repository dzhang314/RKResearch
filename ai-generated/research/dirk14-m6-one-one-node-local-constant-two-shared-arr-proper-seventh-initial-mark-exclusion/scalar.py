#!/usr/bin/env python3
"""Initial proper mark repeated at seventh: separate marked and regular fourth replays."""
from hashlib import sha256
from itertools import permutations
from math import isqrt
from flint import nmod_poly,fq_default_poly_ctx,fmpz_mod_poly_ctx,nmod_mat
from regular_build import build
from sys import argv

assert len(argv)==3 and argv[1] in ("fast","direct") and argv[2] in ("both","marked","regular")
direct=argv[1]=="direct"
branches=("marked","regular") if argv[2]=="both" else (argv[2],)
D=(1,-27,225,-825,1485,-1287,429)
for p in (202751,202987):
    assert p>108 and 429%p and all(p%i for i in range(2,isqrt(p)+1))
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
    def hom(f,b,n):
        return sum((int(f[i])*(b*G)**i*H**(n-i) for i in range(n+1)),Z)
    F=5*(2-X)*(2*X-1)
    phi=[Z,Z,X*inv(2),-(1+X)*inv(3),O*inv(4)]
    p4h=prod(prod([Z,O],[-X,O]),prod([-O,O],[-G,H]))
    integ=lambda f:[Z]+[u*inv(i+1) for i,u in enumerate(f)]
    g=integ(p4h)
    Lnum=[X*(X+1),-6*(X-1)**2]
    Hlnum=add([H*u for u in Lnum],[F*G],-1)
    e0=[F*u for u in add(prod(p4h,integ(phi)),prod(phi,g),-1)]
    e1=add(add([-u for u in prod(p4h,add([Z,F],Lnum,-1))],
               [F*u for u in g]),prod(phi,Hlnum))
    e2=[-u for u in Hlnum]
    assert [max(v.degree() for v in u) for u in (e0,e1,e2)]==[6,5,4]

    def tdiv(f,g):
        q=[Z]*max(0,len(f)-len(g)+1)
        while f and len(f)>=len(g):
            j=len(f)-len(g)
            u=divex(f[-1],g[-1]);q[j]=u
            f=add(f,[Z]*j+[c*u for c in g],-1)
        assert not f
        return pol(q)

    n=104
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
    for b,s in permutations(grid,2):
        u,y=b,s
        missing=tuple(t for t in grid if t not in (b,s))
        W=O
        for t in missing:W*=X-t
        J=I(card[(1-u)%p])
        vals=[C[t]*inv(J(1-t))%p for t in missing]
        q=fit(missing,vals)
        lam=int(q[3]);assert q.degree()==3 and lam
        a=b*X
        wa=W.compose(a);wz=hom(W,b,4)
        v1=divex(-K*H*wa-H*wz,coll)
        v0=divex(K*b*G*wa+a*H*wz,coll)
        UA=-K*b**5*X**4*(2-X)*inv(12)
        ea=-K*q.compose(a)
        ez=H*hom(q,b,3)
        diff=divex(ea-ez,coll)
        L0=a*H*diff+b*X*ez-lam*v1
        L1=-H*diff
        assert max(L0.degree(),L1.degree())<=8
        At=value([L0,L1],a)*b*X*ea
        B=add(prod(prod([v0,v1],[L0,L1]),[P([int(w)]) for w in q]),
              prod([At-lam*L1*v1*a,lam*L1*v1],[P([int(w)]) for w in W]),-1)
        assert len(B)==5 and max(t.degree() for t in B)<=17
        assert value(B,a).is_zero()
        assert sum((w*(b*G)**i*H**(4-i) for i,w in enumerate(B)),Z).is_zero()
        B=[divex(c,H) for c in B]
        Ly=divex(L0+y*L1,H)
        cy=y*inv(429*beta[u])%p
        N=-UA*cy*Ly
        J1=sum((w*((pow(u,i+3,p)*inv(i+3)-u*pow(u,i+2,p)*inv(i+2))%p)
                for i,w in enumerate(B)),Z)
        assert max(c.degree() for c in B)<=15 and N.degree()<=16 and J1.degree()<=15
        if direct:
            J0=int(I(X*(X-u)*W)(u));assert J0 and int(W(y))
            assert int(W(y))*J1==value(B,P([y]))*J0-cy*(v0+y*v1)*Ly
        s0=s*inv(b)%p
        parameters={}
        if "marked" in branches:
            different=(a-y)*(b*G-y*H)
            assert different.degree()==3 and different.gcd(H*F*coll).degree()==0
            n0=N*inv(pow(b,4,p))
            force=value(e0,P([s0]))*J1**2+value(e1,P([s0]))*n0*J1+value(e2,P([s0]))*n0*n0
            assert force.degree()==36
            parameters["marked"]=divex(force,(X-2)*(2*X-1)*different**2)
        if "regular" in branches:
            Wn=[int(c)*pow(b,i-4,p)%p for i,c in enumerate(W)]
            E4,_,_,_,_=build(P,inv,Wn)
            B2=tdiv([pow(b,i,p)*c for i,c in enumerate(B)],prod([-X,O],[-G,H]))
            assert len(B2)==3 and max(c.degree() for c in B2)==12
            assert len(E4)==7 and max(c.degree() for c in E4)==16
            removed=O
            for d in missing:
                Wd=divex(W,X-d)
                Dd=divex(K*Wd.compose(a)+H*hom(Wd,b,3),coll)
                assert Dd.degree()==6 and v0+d*v1==(d-a)*(H*d-b*G)*Dd
                der=value([j*B2[j] for j in range(1,len(B2))],P([d*inv(b)%p]))
                exclusions=guard*(d-a)*(H*d-b*G)*der
                assert Dd.gcd(Dd.derivative()*removed*exclusions).degree()==0
                assert (value(B2,P([d*inv(b)%p]))%Dd).is_zero()
                assert (value(E4,P([d*inv(b)%p]))%Dd**2).is_zero()
                removed*=Dd
                guards+=1
            assert removed.degree()==24
            parameters["regular"]=divex(resultant(B2,E4),removed*removed)

        bad=guard*v1*wa*wz*J1*N*B[-1]*B[0]*value(B,P([u]))*value(B,P([y]))
        for name,E in parameters.items():
            expected=28 if name=="marked" else 56
            assert E.degree()==expected and E.gcd(bad).degree()==0
            sums[name].update((str(b)+","+str(s)+":"+repr(tuple(map(int,E)))+"\n").encode())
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
                ey=b*r;zz=b*rd(G)/rd(H)
                assert ey!=zz and all(q!=zero and WV(q)!=zero and q!=b and q!=s for q in (ey,zz))
                assert BV(ey)==BV(zz)==zero
                p3=t*(t-ey)*(t-b)
                ph=IV(p3)
                assert all(ph(z)!=zero and ph(z)*(z-th)==kap*WV(z) for z in (ey,zz))
                i1=IV(t*p3)
                sl=(i1(b)/ph(b)-i1(ey)/ph(ey))/(b-ey)
                ell=Kp([i1(ey)/ph(ey)-ey*sl,sl])
                assert ph(zz)*ell(zz)==i1(zz)
                p4=t*(t-ey)*(t-b)*(t-zz)
                def fourth_read(x,rr):
                    return p4(x)*(IV(ph)(x)-rr*(x-ell(x)))+(rr-ph(x))*(IV(p4)(x)-rr*(ell(x)-zz))
                if name=="marked":
                    assert fourth_read(y,wy)==zero
                else:
                    A2=Kp([rd(q) for q in B2]);Z6=Kp([rd(q) for q in E4])
                    assert A2.degree()==2 and Z6.degree()==6
                    comm=A2.gcd(Z6)
                    assert comm.degree()==1 and comm[1]!=zero
                    m=-b*comm[0]/comm[1]
                    assert m!=th and BV(m)==zero and WV(m)!=zero
                    assert all(m!=q for q in (ey,zz,one*b,one*s,zero))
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
        cnt=840 if name=="marked" else 1680
        assert counts[name]==cnt
        print(p,name,"fourth",sums[name].hexdigest(),str(cnt),"complete phases; both true quartic reads fail")
