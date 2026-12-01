#!/usr/bin/env python3
"""Proper seventh repeats the later first-debut mark: finite full quartic tests."""
from hashlib import sha256
from itertools import permutations
from math import isqrt
from flint import nmod_poly,fq_default_poly_ctx,fmpz_mod_poly_ctx
from sys import argv

assert len(argv)==2 and argv[1] in ("fast","direct")
direct=argv[1]=="direct"
D=(1,-27,225,-825,1485,-1287,429)
for p in (202751,202987):
    assert p>13 and 429%p and all(p%i for i in range(2,isqrt(p)+1))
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
    remfactor=H*(X-1)**2*(2*X-1)**2
    assert X*H-G==X*coll and H-G==(X-1)*(2*X-1)
    def hom(f,b,n):
        return sum((int(f[i])*(b*G)**i*H**(n-i) for i in range(n+1)),Z)
    dig=sha256();count=0
    for b,s in permutations(grid,2):
        u,y=s,b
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
        assert max(L0.degree(),L1.degree())<=8 and (L0%H).is_zero() and (L1%H).is_zero()
        At=value([L0,L1],a)*b*X*ea
        B=add(prod(prod([v0,v1],[L0,L1]),[P([int(w)]) for w in q]),
              prod([At-lam*L1*v1*a,lam*L1*v1],[P([int(w)]) for w in W]),-1)
        assert len(B)==5 and max(t.degree() for t in B)<=17
        assert value(B,a).is_zero()
        assert sum((w*(b*G)**i*H**(4-i) for i,w in enumerate(B)),Z).is_zero()
        J1=sum((w*((pow(u,i+3,p)*inv(i+3)-u*pow(u,i+2,p)*inv(i+2))%p)
                for i,w in enumerate(B)),Z)
        pb=b**4*(2*X-1)*inv(12)
        cy=y*inv(429*beta[u])%p
        Ly=L0+y*L1
        F=pb*J1+UA*cy*Ly
        assert F.degree()==18
        E=divex(F,remfactor)
        assert E.degree()==12 and E.gcd(guard*v1*wa*wz).degree()==0
        if direct:
            j0=int(I(X*(X-u)*W)(u))
            assert j0 and int(W(y))
            Dy=UA*int(W(y))-pb*(v0+y*v1)
            assert (Dy%((X-1)**2*(2*X-1)**2)).is_zero()
            assert int(W(y))*F==pb*value(B,P([y]))*j0+Dy*cy*Ly
        dig.update((str(b)+","+str(s)+":"+repr(tuple(map(int,E)))+"\n").encode())
        lead,parts=E.factor()
        assert int(lead)==int(E[12])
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
            assert rd(E)==zero
            BV=Kp([rd(w) for w in B])
            WV=Kp([int(w) for w in W])
            TH=-rd(v0)/rd(v1)
            ka=rd(UA)/rd(v1)
            assert ka!=zero and BV.degree()==4 and BV(0)*BV(u)*BV(y)*BV(TH)!=zero
            assert BV.gcd(WV).degree()==0
            ey=b*r;zz=b*rd(G)/rd(H)
            assert BV(ey)==BV(zz)==zero and ey!=zz
            IV=lambda q:Kp([0]+[w/(one*(i+1)) for i,w in enumerate(q)])
            j1=IV(t*(t-u)*BV)(u)
            wy=rd(pb)
            assert wy!=zero and j1!=zero
            assert wy*j1+rd(UA)*cy*rd(Ly)==zero
            low=t*(t-ey)*(t-y)
            phi=IV(low)
            assert phi(y)==wy
            assert all(phi(z)!=zero and phi(z)*(z-TH)==ka*WV(z) for z in (ey,zz))
            JJ=(t-u)*(t-y)
            def quotient(N,D):
                if not direct:
                    c,v,_=D.xgcd(BV)
                    assert c.degree()==0 and c[0]!=zero
                    out=(N*(v/c[0]))%BV
                else:
                    cols=[(D*t**j)%BV for j in range(4)]
                    rhs=N%BV
                    L=[[c[i] for c in cols]+[rhs[i]] for i in range(4)]
                    for i in range(4):
                        j=next(j for j in range(i,4) if L[j][i]!=zero)
                        L[i],L[j]=L[j],L[i]
                        h=L[i][i]
                        L[i]=[w/h for w in L[i]]
                        for j in range(4):
                            if j!=i:
                                h=L[j][i]
                                L[j]=[a-h*b for a,b in zip(L[j],L[i])]
                    out=Kp([row[4] for row in L])
                assert out.degree()<=3 and ((out*D-N)%BV).is_zero()
                return out
            for Den in (t*(t-TH),t):
                pp=t*JJ*quotient(ka*WV,Den)
                IP=IV(pp)
                assert IP(u)==zero
                dif,rem=divmod(IP,t-u)
                assert rem.is_zero()
                wf=quotient((t-TH)*dif,ka*WV)
                assert IP(y)-(y-u)*wy*wf(y)!=zero
            case+=f.degree()*k
        assert rec==E and case==12
        count+=case
    assert count==360
    print(p,"30 full degree-12 later-mark eliminants",dig.hexdigest())
    print("360 actual early phases; both genuine quartic reads fail on each")
