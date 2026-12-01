#!/usr/bin/env python3
from itertools import combinations
from math import lcm,isqrt
from flint import fmpz_mod_mpoly_ctx,fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx
D=[1,-27,225,-825,1485,-1287,429]
def matrix_rank(cols,n):
    if not cols:return 0
    a=[list(row) for row in zip(*cols)]
    rank=0
    for j in range(len(cols)):
        k=next((k for k in range(rank,n) if not a[k][j].is_zero()),None)
        if k is None:continue
        if k!=rank:a[k],a[rank]=a[rank],a[k]
        for k in range(rank+1,n):
            w=a[k][j]/a[rank][j]
            if not w.is_zero():a[k]=[x-w*y for x,y in zip(a[k],a[rank])]
        rank+=1
        if rank==n:return n
    return rank

for p in (202751,202987):
 assert all(p%i for i in range(2,isqrt(p)+1)) and (2*3*5*7*429)%p
 C=fmpz_mod_poly_ctx(p);X=C.gen();dp=C(D)
 roots=[a for a in range(p) if int(dp(a))==0]
 assert len(roots)==6 and 0 not in roots and 1 not in roots
 M=fmpz_mod_mpoly_ctx.get(("r","u"),modulus=p);r,u=M.gens()
 H=1+r*r-4*r;g=-r*(1+r);A=r**3*(2-r);W=3*g**4-4*(1+r)*g**3*H+6*r*g*g*H*H
 h=1+X*X-4*X;gb=-X*(1+X);Y=X**3*(2-X);zz=3*gb**4-4*(1+X)*gb**3*h+6*X*gb*gb*h*h
 guard=[X**3*(X-2)**2*(X-1)*h**4,X**3*(X-1)*(2*X-1)**2*h**4,
        X**3*(X-1)*(X+1)]
 guardlate=X**12*(X-1)**14*(2*X-1)**8*(X-2)**4*(X+1)**2
 def pl(z):
    dd=z.to_dict(); return C([int(dd.get((i,0),0)) for i in range(z.degrees()[0]+1)])
 def prim(pol,a):
    return sum(int(c)*pow(a,i+2,p)*pow(i+2,-1,p) for i,c in enumerate(pol.coeffs()))%p
 def factors(x):
    v,f=x.factor(); z=C([int(v)])
    for m,n in f:
        assert m.is_irreducible() and n>0
        z*=m**n
    assert z==x and sum(m.degree()*m1 for m,m1 in f)==x.degree()
    return f
 def embed(T,m):return T([int(c) for c in m.coeffs()])
 fields={}
 def getfield(d):
    if d not in fields:
        K=fq_default_ctx(p,d);fields[d]=(K,fq_default_poly_ctx(K))
    return fields[d]
 def linear_roots(T,m):
    v,fac=m.factor()
    a=T([v]); roots=[]
    for b,n in fac:
        assert b.degree()==1 and n==1
        a*=b
        roots.append(-b[0]/b[1])
    assert a==m and len(roots)==m.degree()
    return roots
 failures=[]; counts=[0,0,0,0,0]; degrees={}; drops=0
 for a in roots:
    P=dp//(X-a);aa=prim(P,a)
    V=C([0]);weights={}
    for b in roots:
        if b==a:continue
        card=P//(X-b)
        d=(prim(card,a)-aa*pow(a-b,-1,p))%p
        weights[b]=d
        V+=card*((-d*prim(P,b)*pow(b,-1,p)*pow(int(card(b)),-1,p))%p)
    assert V.degree()==4 and V.gcd(V.derivative()).is_one()
    assert all(weights[b] and int(V(b))*b%p==(-weights[b]*prim(P,b))%p for b in weights)
    vsplit=lcm(*(f.degree() for f,n in factors(V)))
    vroots={}
    for th in roots:
        if th==a:continue
        Q0=P//(X-th);U0=C([0])
        for b in roots:
            if b not in (a,th):
                card=Q0//(X-b);U0-=card*pow(weights[b]*int(card(b))%p,-1,p)
        assert all(int(U0(b))*weights[b]%p==p-1 for b in weights if b!=th)
        qc=[int(c) for c in Q0.coeffs()]
        F=sum(c*u**j*((2*r-1)*r**j-A) for j,c in enumerate(qc))
        G=sum(c*u**j*((2*r-1)*g**j*H**(4-j)-W) for j,c in enumerate(qc))
        R0,rem=divmod(pl(F.resultant(G,"u")),guardlate)
        assert rem.is_zero() and R0.degree()==16 and R0.gcd(3*X*X-7*X+3).is_one()
        arr=[R0]; ys=(h,X*h,gb)
        for i,den in enumerate(ys):
            E=[sum(qc[j]*(th*b)**j*den**(4-j) for j in range(5)) for b in ys]
            Gi=(zz*E[1]-Y*h**4*E[2],(2*X-1)*h**4*E[2]-zz*E[0],(2*X-1)*E[1]-Y*E[0])[i]
            N,rem=divmod(Gi,guard[i]);assert rem.is_zero() and N.degree()==(7,7,8)[i]
            arr.append(N)
        for loc,mod in enumerate(arr):
            i=None if loc==0 else loc-1
            for m,e in factors(mod):
                K,T=getfield(lcm(vsplit,m.degree()));x=T.gen()
                dg=K.degree()
                if dg not in vroots:
                    vroots[dg]=linear_roots(T,embed(T,V))
                VR=vroots[dg]
                q=linear_roots(T,embed(T,m))[0]
                H0=1+q*q-4*q;g0=-q*(1+q); ar=q**3*(2-q)
                W0=3*g0**4-4*(1+q)*g0**3*H0+6*q*g0*g0*H0*H0
                Q=embed(T,Q0); U=embed(T,U0); VV=embed(T,V)
                assert not H0.is_zero()
                if i is None:
                    f0=T([c*((2*q-1)*q**j-ar) for j,c in enumerate(qc)])
                    f1=T([c*((2*q-1)*g0**j*H0**(4-j)-W0) for j,c in enumerate(qc)])
                    assert f0.degree()==4
                    b=f0.gcd(f1)
                    assert b.degree()==1
                    u0=-b[0]/b[1]
                    ss=[u0,q*u0,g0*u0/H0]
                    ww=[Q(v) for v in ss]
                    wa=None
                else:
                    xx=(H0,q*H0,g0);d=xx[i]
                    assert not d.is_zero()
                    ss=[th*v/d for v in xx]
                    rr=(ar,2*q-1,(2*q-1)*H0**4)[i]
                    assert not rr.is_zero()
                    ww=[Q(v) for v in ss]
                    if i==0:ww[0]=ww[1]*(2*q-1)/ar
                    elif i==1:ww[1]=ww[0]*ar/(2*q-1)
                    else:ww[2]=ww[0]*W0/((2*q-1)*H0**4)
                    wa=ww[i]
                assert all(not z.is_zero() for z in ss)
                assert all(not (z-y).is_zero() for z,y in combinations(ss,2))
                K3=T([1]); W3=T([0])
                for z in ss:K3*=x-z
                for j,z in enumerate(ss):
                    c0=x;d=z
                    for k,b in enumerate(ss):
                        if k!=j:c0*=x-b;d*=z-b
                    W3+=ww[j]*c0/d
                assert W3(0).is_zero() and [W3(v) for v in ss]==ww
                def J(f):return T([0]+[a*pow(j+1,-1,p) for j,a in enumerate(f.coeffs())])
                J0=J(W3);J1=J(x*K3)
                def det(rows):
                    (a0,a1,a2),(b0,b1,b2),(c0,c1,c2)=rows
                    return a0*(b1*c2-b2*c1)-a1*(b0*c2-b2*c0)+a2*(b0*c1-b1*c0)
                tail=[z for j,z in enumerate(ss) if j!=i]
                strip=T([1])
                for z in tail:strip*=x-z
                # True grade-four, anchored ordinary contact on a fourth *regular* head.
                Cc=[];nn=x*K3;qd=Q-W3
                Jx=nn*J0+qd*J1
                for j,k in combinations(range(3),2):
                    a0,b0=ss[j],ss[k];v0,w0=ww[j],ww[k]
                    ca=nn*J0(a0)+qd*J1(a0); cb=nn*J0(b0)+qd*J1(b0)
                    CC=(b0-a0)*v0*w0*Jx+Q*(w0*(x-b0)*ca+v0*(a0-x)*cb)
                    c,rn=divmod(CC,strip);assert rn.is_zero()
                    Cc.append(c)
                Vth=VV(th);qth=Q(th);Uth=U(th);Tf=K(prim(P,th))
                assert all(not z.is_zero() for z in (Vth,qth,Tf))
                for ep in (0,1):
                    for vv in combinations(VR,2+ep):
                        B=T([1])
                        for b in vv:B*=x-b
                        L0,err=divmod(VV,B);assert err.is_zero()
                        As=[];Bs=[]
                        for j,z in enumerate(ss):
                            if j==i:
                                As.append(th**ep*qth*Vth*wa)
                                Bs.append(B(th)*(th*Uth*Vth*wa-Tf*(wa-qth)))
                            else:
                                As.append(Q(z));Bs.append(z**(1-ep)*U(z)*B(z))
                        dA=As[0]*As[1]*As[2]
                        # Homogeneous calibrated quadratic R/D; no division by a head amplitude.
                        R=T([0])
                        for j,z in enumerate(ss):
                            c0=T([1]);dd=K(1);ff=-Bs[j]
                            for k,y in enumerate(ss):
                                if k!=j:c0*=x-y;dd*=z-y;ff*=As[k]
                            R+=ff*c0/dd
                        Kt=Q*R+dA*x**(1-ep)*U*B
                        # Subtract the universally paid earlier regular root factors.
                        zt,err=divmod(Kt,strip);assert err.is_zero()
                        exp=6-len(tail)
                        key=(loc,ep,zt.degree())
                        degrees[key]=degrees.get(key,0)+1
                        common=zt
                        for c in Cc:common=common.gcd(c)
                        d0=zt.degree()
                        assert 0<d0<=exp
                        if d0!=exp:drops+=1
                        image=[c*x**j%zt for c in Cc for j in range(d0)]
                        cols=[[h[k] for k in range(d0)] for h in image]
                        assert (matrix_rank(cols,d0)==d0)==common.is_one()
                        if not common.is_one():
                            failures.append((a,th,loc,ep,"regular",zt.degree(),common.degree(),m.degree()))
                        else:counts[loc]+=1
                        if i is not None: continue
                        # If theta is fourth, recover its actual amplitude homogeneously.
                        dd=dA*Tf-th**ep*Kt(th)*L0(th)
                        dhead=dA*qth*Tf
                        W4=th*K3(th)*dd*W3+(dhead-dd*W3(th))*x*K3
                        J4=J(W4)
                        rows=[(v,z*v,J4(z)) for z,v in zip(ss,ww)]
                        rows.append((dhead,th*dhead,dd*J4(th)))
                        assert [W4(z) for z in ss]==[th*K3(th)*dd*v for v in ww]
                        assert W4(th)==th*K3(th)*dhead
                        nz=any(not det(M).is_zero() for M in combinations(rows,3))
                        assert (matrix_rank(rows,3)==3)==nz
                        if not nz:
                            failures.append((a,th,loc,ep,"theta fourth",m.degree()))
                        else:counts[4]+=1
 assert not failures and all(counts)
 assert drops=={202751:0,202987:2}[p]
 print(p,"joint ratio/fixed-divisor coverage",counts,"regular-hull residue leading drops",drops,
       "; gcd / quotient ranks and theta-fourth direct combined ranks agree",flush=True)
