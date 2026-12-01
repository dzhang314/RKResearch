#!/usr/bin/env python3
"""Exact RRR pure fourth: full scale quartics and both true fifth types."""
from itertools import combinations
from math import isqrt
from hashlib import sha256
from flint import nmod_poly,fq_default_poly_ctx,fmpz_mod_poly_ctx
from sys import argv

assert len(argv)==2 and argv[1] in ("fast","direct")
direct=argv[1]=="direct"
D=(1,-27,225,-825,1485,-1287,429)
for p in (2591,5581,202751):
    assert p>13 and 429%p and all(p%i for i in range(2,isqrt(p)+1))
    P=lambda a=():nmod_poly(list(a),p)
    X,O,Z=P((0,1)),P((1,)),P()
    inv=lambda t:pow(int(t)%p,-1,p)
    D0=P(D);J0=P((3,-7,3))
    grid=tuple(sorted(int(t) for t,k in D0.roots() if k==1))
    rr=tuple(sorted(int(t) for t,k in J0.roots() if k==1))
    assert len(grid)==6 and len(rr)==2 and 0 not in grid and 1 not in grid
    assert {(1-t)%p for t in grid}==set(grid)
    rd=429*O;rj=3*O
    for t in grid:rd*=X-t
    for r in rr:rj*=X-r
    assert rd==D0 and rj==J0
    md=fmpz_mod_poly_ctx(p)
    dig=sha256();count=0
    for s0,s1 in combinations(grid,2):
        missing=tuple(t for t in grid if t not in (s0,s1))
        W=O
        for t in missing:W*=X-t
        for r in rr:
            h=(r*r-4*r+1)%p
            assert r*(r-1)*(r+1)*(r-2)*(2*r-1)*h%p
            z=-r*(r+1)*inv(h)%p
            old=(1,r,z)
            assert len(set(old))==3 and 0 not in old
            I=lambda f:P([0]+[int(c)*inv(i+1) for i,c in enumerate(f)])
            ph=I(X*(X-1)*(X-r))
            w0,w1,w2=(inv(ph(t)) for t in old)
            f=P([int(c)*((r-1)*(pow(z,i,p)*w2-w0)-(z-1)*(pow(r,i,p)*w1-w0))
                 for i,c in enumerate(W)])
            assert f.degree()==4 and int(f[4])!=0
            if direct:
                def det3(a,b,c):
                    return (a[0]*(b[1]*c[2]-b[2]*c[1])
                            -a[1]*(b[0]*c[2]-b[2]*c[0])
                            +a[2]*(b[0]*c[1]-b[1]*c[0]))%p
                for i in range(5):
                    ws=[pow(t,i,p)*u%p for t,u in zip(old,(w0,w1,w2))]
                    assert int(f[i])==int(W[i])*det3((1,1,ws[0]),(1,r,ws[1]),(1,z,ws[2]))%p
            dig.update((str(s0)+","+str(s1)+","+str(r)+":"+repr(tuple(map(int,f)))+"\n").encode())
            lead,parts=f.factor()
            assert int(lead)==int(f[4])
            rec=P([int(lead)])
            case=0
            for a0,k in parts:
                e=a0.degree()
                assert e>=1 and k>=1 and int(a0[e])==1
                rec*=a0**k
                mod=md([int(c) for c in a0]);assert mod.is_irreducible()
                K=fq_default_poly_ctx(modulus=mod)
                assert [int(c) for c in K.base_field().modulus()]==[int(c) for c in a0]
                t,one,zero=K([0,1]),K([1])[0],K([])[0]
                a=K.base_field().gen()
                assert a!=zero and K([int(c) for c in f])(a)==zero
                Wp=K([1])
                for q in missing:Wp*=t-q/a
                assert all(Wp(u)!=zero and a*u!=s0 and a*u!=s1 for u in old)
                I=lambda f:K([0]+[c/(one*(i+1)) for i,c in enumerate(f)])
                def fit(cs,ys):
                    out=K([])
                    for j,c in enumerate(cs):
                        q=K([1])
                        for l,d in enumerate(cs):
                            if l!=j:q*=(t-d)/(c-d)
                        out+=q*ys[j]
                    assert all(out(c)==y for c,y in zip(cs,ys))
                    if direct:
                        co=list(ys)
                        for j in range(1,len(cs)):
                            for i in range(len(cs)-1,j-1,-1):
                                co[i]=(co[i]-co[i-1])/(cs[i]-cs[i-j])
                        a2=K([])
                        for x,y in reversed(tuple(zip(cs,co))):a2=a2*(t-x)+y
                        assert a2==out
                    return out
                p3=t*(t-1)*(t-r)
                phi=I(p3);p4=(t-z)*p3
                pe=I(t*p3)
                ell=fit((one,one*r),[pe(1)/phi(1),pe(r)/phi(r)])
                assert ell(0)==z and pe(z)==phi(z)*ell(z)
                l=ell-z
                G0=I(p4);G1=I(t*p4)
                V=fit((one,one*r,one*z,zero),[G1(q)/phi(q) for q in old]+[zero])
                for mark in (s0/a,s1/a):
                    assert l(mark)!=zero and G1(mark)*l(mark)-G0(mark)*V(mark)!=zero
                    if direct:assert G1(mark)-(G0(mark)/l(mark))*V(mark)!=zero
                F=phi(1)*Wp(r);B=phi(r)*Wp(1)
                assert F*B*(B-F)!=zero
                theta=(B*r-F)/(B-F)
                Tn=phi(1)*(1-theta)*Wp;Td=Wp(1)*(t-theta)
                assert all(Td(q)!=zero and Tn(q)==phi(q)*Td(q) for q in old)
                base=t*(t-1)*(t-r)*(t-z)
                f0,rm=divmod(G0*Td-Tn*l,base);assert rm.is_zero()
                f1,rm=divmod(G1*Td-Tn*V,base);assert rm.is_zero()
                assert f0.degree()==2 and f1.degree()==3 and f0.gcd(f1).degree()==0
                if direct:
                    c0=[[f0[i-j] if 0<=i-j<=2 else zero for i in range(5)] for j in range(3)]
                    c1=[[f1[i-j] if 0<=i-j<=3 else zero for i in range(5)] for j in range(2)]
                    M=[list(row) for row in zip(*(c0+c1))]
                    for i in range(5):
                        j=next(j for j in range(i,5) if M[j][i]!=zero)
                        M[i],M[j]=M[j],M[i]
                        d=M[i][i];assert d!=zero
                        for j in range(i+1,5):
                            m=M[j][i]/d
                            M[j]=[u-m*v for u,v in zip(M[j],M[i])]
                case+=e*k
            assert rec==f and case==4
            count+=case
    assert count==120
    print(p,"30 true degree-four scale polynomials",dig.hexdigest())
    print("120 complete early phases, 240 true marked fifth and 120 full (2,3) regular fifth rejects")
