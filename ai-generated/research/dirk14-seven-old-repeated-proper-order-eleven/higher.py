"""Exact affine two-marker rank and literal order-eleven realization."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/"dirk14-seven-old-repeated-proper-donor"))
from scalar import (U,B,J,I,q,fmpq_mat,numerator,real_nodes,exact,necessary_rank)
from physical import (arb,Z,O,nz,sm,dot,solve,ev,push,sig,jsig,old)

def reduced(D):
    a,P,H,kap,u,T,L,_,_=D
    r,s,t,v=a
    W=(U-u)*kap
    K=fmpq_mat([[(W*U**j % L)[i] for j in range(7)]for i in range(7)])
    assert K.det()
    def divrem(p):
        b=p%L
        ans=K.solve(fmpq_mat([[b[i]]for i in range(7)]))
        return [ans[i,0]for i in range(7)]
    def aff(p):
        n=numerator(L,J(p))
        return [divrem(U**j*n)[-1] for j in range(3)]+[n(r)/L.derivative()(r)]
    ell=L(s)/((s-r)*L.derivative()(r))
    def F(poly,x):return sum((z*x**j for j,z in enumerate(poly)),q(0))
    S=[s**i/W(s)-F(divrem(U**i),s)for i in range(3)]+[-ell]
    Q=[T,T*U,B*(U-u)*(U-r),B*(U-u)*(U-s)]
    C=[aff(p)for p in Q]
    K2=fmpq_mat([*C[:3],S])
    d=K2.det()
    assert d
    mod=lambda z:int(z.numerator)%65521*pow(int(z.denominator),-1,65521)%65521
    assert mod(d)==65266
    print("Exact q0,q1 plus zero-first-read compatibility minor:",mod(d), "mod 65521.",flush=True)
    return Q,C,S,L,W

def build(D,R):
    aa,P,H,kap,u,T,L,_,_=D
    Q,C,S,L,W=R
    roots=real_nodes(P,H,kap,u,aa)
    r,s,t,v=map(arb,aa)
    f=arb(u);x=(O+f)/2
    ord=[r,s,t,v,r,*roots]
    X=[(O+y)/2 for y in ord]
    y,z=X[-1],X[-2]
    co=lambda p:ev(kap,p)/ev(H.derivative(),p)
    w=[co(a)for a in ord];w[0]/=2;w[4]/=2
    bold=[co(O),co(-O)]
    lam=2*(3*x-y)*(x-y)/(3*x*x)
    Hy=-x*x*y*y/(4*(x-y))
    Hp=-x*x*z*z*(3*y-z)/(4*(x-y)*(3*z-y))
    bv=[[arb(a) for a in rr]for rr in C[:2]]
    for U0 in roots[-2:][::-1]:bv.append([O,U0,U0*U0,Z])
    p=solve(bv,[Z,Z,Hy*ev(W,roots[-1]),Hp*ev(W,roots[-2])])
    Qs=dot(list(map(arb,S)),p)
    assert nz(Qs)
    print("Live final-two h contacts, 4x4 cofactor pivot and nonzero true s-row leverage.",flush=True)
    coeff=lambda p_:dot(p[:3],[O,p_,p_*p_])
    h=[wi*(coeff(k)/ev(W,k)+(p[-1]if i==4 else -p[-1]if i==0 else Z))
       for i,(wi,k) in enumerate(zip(w,ord))]
    vals=[-dot(list(map(arb,rr)),p)/Qs for rr in C]
    vals[:2]=[Z,Z] # by the two exact equations in the linear solve
    er=[ev(a,s)for a in Q]
    rr=[ev(a,r)for a in Q]
    # vals = the functional on W specified by its values on basis Q.
    # It annihilates q0,q1, hence it factors through r,s, and we keep r- output zero.
    bl=vals[2]/er[2]
    br=vals[3]/rr[3]
    Lp=L.derivative()
    # Ordinary weighted output controls and their seven forced responses.
    E=[B*(U-u)*U**j for j in range(4)]
    nn=[numerator(L,J(a))for a in E]
    ell=lambda k:ev(L,s)/((s-k)*ev(Lp,k))
    M=[[Z]*(i+1)for i in range(9)]
    M[1]=[br,bl]
    for i in range(2,9):
        k=min(i+1,4)
        A=[[ev(p,v_)for v_ in ord[:k]]for p in E[:k]]
        b=[ev(a,ord[i])/ev(Lp,ord[i])-ell(ord[i])*(br*ev(e,r)+bl*ev(e,s))
           for a,e in zip(nn[:k],E[:k])]
        M[i][:k]=solve(A,b)
    # Finally fix all ordinary column moments against the prescribed actual h,D2.
    # The terminal moment t_j is forced by d_f (the early pair cannot tap ordinary inputs).
    tt=[2*h0/(x*x)for h0 in h]
    V=[[p_**j for p_ in X[-3:]]for j in range(3)]
    for j,k in enumerate(X):
        m=[w[j]*k**(l+1)/(l+1)+(lam*h[j]if l==2 else Z)-x**l*tt[j]for l in range(3)]
        res=[m[l]-sm(X[i]**l*M[i][j]for i in range(j,9))for l in range(3)]
        cc=solve(V,res)
        for i,d in zip(range(6,9),cc):
            if i>=j:M[i][j]+=d
            else:assert d.contains(0)
    Wraw=[Z,Z,O,*w,-O]
    Uraw=[3*O/5,O/5,f,*ord,f]
    Xraw=[(O+k)/2 for k in Uraw]
    c=[O-x0 for x0 in Xraw]
    N=[[Z]*(i+1)for i in range(13)]
    for i in range(9):
        for j in range(i+1):N[i+3][j+3]=M[i][j]/w[i]
    N[-1][3:12]=[-t for t in tt]
    N[-1][-1]=x
    Sigma=[sig(k)for k in c]
    A=list(map(list,zip(*Sigma[:3])))
    for i in range(2,13):
        b=[j-dot(N[i][3:],[s0[k]for s0 in Sigma[3:i+1]])for k,j in enumerate(jsig(c[i]))]
        N[i][:3]=solve(A,b)
    d=[Z]*13;d[2]=x*x/2;d[-1]=-d[2]
    ha=push(N,d)
    assert all((h0-hi).contains(0)for h0,hi in zip(ha[3:12],h))
    G=push(N,ha)
    D2=[a-w0*x0**3/3 for a,w0,x0 in zip(push(N,[w0*x0**2 for w0,x0 in zip(Wraw,Xraw)]),Wraw,Xraw)]
    eta=(D2[-1]-lam*ha[-1])/d[-1]
    assert all((a-lam*b-eta*c).contains(0)for a,b,c in zip(D2,ha,d))
    G2=push(N,D2)
    wpro=[ha,D2]
    for h0 in wpro:
        assert all(h0[i].contains(0)for i in range(2))
        assert all(dot(h0,[(u0*u0-O)*u0**j for u0 in Uraw]).contains(0)for j in range(6))
    ins=[[Z,Z,*[ev(p,z)for z in Uraw[2:]]]for p in Q]+list(map(list,zip(*Sigma)))
    assert all(dot(a,b).contains(0)for a in (G,G2)for b in ins)
    print("Literal 13 new rows assembled causally; true h targets, D2 tie and both unpadded actions on Z7 enclosed.",flush=True)
    return N,(c,Xraw,Wraw,bold,d,ha,D2)
