#!/usr/bin/env python3
"""Literal original row assembly for the fixed-zero-self quintic research fold."""
def ev(p,x):
    t=0
    for u in p[::-1]:t=t*x+u
    return t
def mp(a,b):
    r=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):r[i+j]=r[i+j]+x*y
    return r
def plus(a,b):
    return [(a[i]if i<len(a)else 0)+(b[i]if i<len(b)else 0)for i in range(max(len(a),len(b)))]
def scale(a,x):return [x*y for y in a]
def hull(xs):
    p=[1]
    for x in xs:p=mp(p,[-x,1])
    return p
def dot(a,b):
    assert len(a)==len(b)
    return sum(x*y for x,y in zip(a,b))
def bases(xs):
    w=[]
    for i,x in enumerate(xs):
        L=hull([y for j,y in enumerate(xs)if i!=j])
        w.append(scale(L,1/ev(L,x)))
    return w
def fit(xs,ys):
    assert len(xs)==len(ys)
    return [sum(y*p[j]for p,y in zip(bases(xs),ys))for j in range(len(xs))]
def solve(xs,targets):return [dot(p,targets)for p in bases(xs)]
def J(a):return [0,*[c/(i+1)for i,c in enumerate(a)]]
def jv(a,xj):return ev(J(a),xj)
def inv(a,k):
    r=[1]
    for i in range(1,k+1):r.append(-sum(a[j]*r[i-j]for j in range(1,i+1)))
    return r
def loc(z,u,g,n):
    t=(1-z)/(2*z+1)
    lam=-(2*z+1)*(4*z-1)/((z-1)*(8*z+1))
    L=[z,-z*(4*z-1)/(z+2),z*(4*z-1)*(z*z+11*z-3)/((z+2)*(4*z+5)),
       -z*(4*z-1)*(7*z**3+23*z*z-14*z+2)/((z+1)*(z+2)*(4*z+5))]
    d=[1,-1,*L]; ii=inv(d,5)
    ys=[n(0),n(1),n("1/2"),u,n("3/5"),n("-6/5"),n("-12/25")]
    Phi=hull(ys[1:])
    M=mp(Phi[::-1],ii)[:6][::-1]
    e4=Phi[0]-sum(M[-i-1]*d[6-i]for i in range(1,6))
    ii=inv([*d,e4],6)
    mm=[-L[3],-L[2],-L[1],-L[0],1,-1]
    T=sum(mm[j]*ii[j+1]/(j+2)for j in range(6))
    p6top=T-(2*z+1)/(6*z)*e4
    c=[n(0),*[y/ev(M,y)for y in ys[1:]]]
    g2=g*ys[2]**3/6
    P={0:[0],1:[0],2:fit(ys[1:3],[1/(6*c[1]),g2/c[2]])}
    G=[a*ev(P[2],y)for a,y in zip(c,ys)]
    A=[[n(0)],[n("1/2"),n("1/2")]]
    def target(j,i):return ys[i]**(j+1)/(j+1)+c[i]*ev(P[j],ys[i])
    def row(i):return solve(ys[:i+1],[target(j,i)for j in range(i+1)])
    def delta(j):
        return [(dot(a,[y**j for y in ys[:i+1]])-ys[i]**(j+1)/(j+1))/c[i]
                for i,a in enumerate(A)if i]
    A.append(row(2))
    P[3]=mp(P[2],fit(ys[1:3],[d/ev(P[2],y)for d,y in zip(delta(3),ys[1:3])]))
    H=scale(mp(P[2],[-1,1]),(dot(A[2],G[:3])-G[2]/2)/((ys[2]-1)*G[2]))
    hv=[gg/2+cc*ev(H,y)for gg,cc,y in zip(G,c,ys)]
    A.append(row(3))
    r4=dot(A[3],G[:4])-hv[3]
    piv=[]
    for i in (4,5):
        # Actual g equals this scalar interpolant on all current donors.
        f=fit(ys[:i+1],G[:i+1]);y=ys[i]
        want=(hv[i]-jv(f,y)-c[i]*sum(f[j]*ev(P[j],y)for j in range(i)))/(c[i]*f[i])
        dst0=fit(ys[1:i],delta(i));hh=hull(ys[1:i])
        P[i]=plus(dst0,scale(hh,(want-ev(dst0,y))/ev(hh,y)))
        piv.append(f[i])
        A.append(row(i))
    P[6]=plus(fit(ys[1:6],delta(6)),scale(hull(ys[1:6]),p6top))
    A.append(row(6))
    r7=dot(A[6],G)-hv[6]
    s=[g*y for g,y in zip(G,ys)]
    S=fit(ys[1:],[dot(a,s[:i+1])/c[i]for i,a in enumerate(A)if i])
    return [r4,S[4]],(t,lam,ys,Phi,M,c,P,G,H,S,A,piv,r7)
