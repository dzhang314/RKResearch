#!/usr/bin/env python3
"""Independent exact witnesses for the padded finite-opening eliminant and its singular fibres."""
from fractions import Fraction as F
from itertools import permutations
from math import comb, isqrt, lcm, prod
from sys import argv
assert argv[1:] in ([],["direct"])
direct=bool(argv[1:])
D6=(1,-27,225,-825,1485,-1287,429)
assert tuple(sum((-1)**j*comb(k,j)*D6[k] for k in range(j,7)) for j in range(7))==D6
def raw(a):return F(a) if direct else a%p
def red(a):
    a=F(a)
    assert a.denominator%p
    return a.numerator*pow(a.denominator,-1,p)%p
def di(a,b):
    assert red(b)
    return F(a)/F(b) if direct else a*pow(b%p,-1,p)%p
def sf(a,b):return tuple(raw(v*b) for v in a)
def ad(*ps):
    return tuple(raw(sum(f[i] for f in ps if i<len(f))) for i in range(max(map(len,ps),default=0)))
def mo(a,b):
    ps=[0]*(len(a)+len(b)-1)
    for i,u in enumerate(a):
        for j,v in enumerate(b):ps[i+j]=raw(ps[i+j]+u*v)
    return tuple(ps)
def pr(*ps):
    r=(raw(1),)
    for q in ps:r=mo(r,q)
    return r
def ip(ts,vs,x):
    return raw(sum(v*prod(di(x-w,t-w) for w in ts if w!=t) for t,v in zip(ts,vs)))
def row(nodes,rhs):
    if not direct:
        return [ad(*(sf(v,di(h,t*prod(t-y for y in nodes if y!=t))) for h,v in zip(
            pr(*[(-y,1) for y in nodes if y!=t]),rhs))) for t in nodes]
    n=len(nodes)
    A=[[t**k for t in nodes] for k in range(1,n+1)]
    B=list(rhs)
    for j in range(n):
        i=next(i for i in range(j,n) if red(A[i][j]))
        A[i],A[j],B[i],B[j]=A[j],A[i],B[j],B[i]
        inv=di(1,A[j][j])
        A[j]=[x*inv for x in A[j]]
        B[j]=sf(B[j],inv)
        for k in range(n):
            if k==j:continue
            v=A[k][j]
            A[k]=[x-v*y for x,y in zip(A[k],A[j])]
            B[k]=ad(B[k],sf(B[j],-v))
    assert A==[[int(i==j) for j in range(n)] for i in range(n)]
    return B
def det_mod(A):
    A=[list(v) for v in A];v=1
    for j in range(len(A)):
        i=next((i for i in range(j,len(A)) if A[i][j]%p),None)
        if i is None:return 0
        if i!=j:A[i],A[j],v=A[j],A[i],-v
        v=v*A[j][j]%p
        for i in range(j+1,len(A)):
            k=di(A[i][j],A[j][j])
            A[i]=[(a-k*b)%p for a,b in zip(A[i],A[j])]
    return v%p
def det_exact(A):
    ds=[lcm(*(F(t).denominator for t in r)) for r in A]
    B=[[int(F(t)*d) for t in r] for d,r in zip(ds,A)]
    n=len(B)
    v=[1]+[0]*((1<<n)-1)
    for mask in range(1,1<<n):
        k=mask.bit_count()-1
        inds=[i for i in range(n) if mask>>i&1]
        v[mask]=sum((-1)**(k-pos)*B[k][i]*v[mask^(1<<i)] for pos,i in enumerate(inds))
    return F(v[-1],prod(ds))
def evaluate(f,x):
    v=0
    for a in reversed(f):v=raw(v*x+a)
    return v
def add_linear(f,v):
    return ad(f,(0,v))
def initial(a,b,c,X):
    u=di(di(b**3,6)-X,a*(b-a))
    db=raw(di(b,2)-di(a,b)*u)
    e=di(a**3,6)
    def lp(t):
        return raw(di(3*a*X,2)+(X*(b-di(a,2))+di(b**3*(b-2*a),12))*di(t-a,b-a))
    def hp(t):
        return raw(di(a*X,2)+(X*(db-di(a,2))+e*u)*di(t-a,b-a))
    w=row((a,b,c),[(di(X*c*c,2),),(di(X*c**3,3),X),(di(X*c**4,4),lp(c))])
    P=ad(sf(w[0],e),sf(w[1],X),(0,)+w[2],(0,-hp(c)))
    return e,u,db,lp,hp,w,P
def interp_coeffs(ts,vs,s):
    return ad(*(sf(v,prod(di(s-w,t-w) for w in ts if w!=t)) for t,v in zip(ts,vs)))
def coefficients(a,b,c,r,X,pr0):
    e,u,db,lp,hp,w,P=initial(a,b,c,X)
    a_nodes=(a,b,c)
    l5=interp_coeffs(a_nodes,((0,di(9*X*a*a,5)),(0,raw(u*a**4+db*b**4-di(b**5,5))),
        ad(*(sf(v,t**4) for t,v in zip(a_nodes,w)),(-di(X*c**5,5),))),r)
    k1=interp_coeffs(a_nodes,((0,di(X*a*a,2)),(0,raw(u*e*a+db*X*b)),
        ad(sf(w[0],e*a),sf(w[1],X*b),sf((0,)+w[2],c))),r)
    # R_t^1 is the slope of the scaled four-row tap in Z; R_t^0=XY*pr0_t.
    slopes=row((a,b,c,r),[(raw(0),),(0,X),(0,lp(r)),l5])
    pl=ad((e*pr0[0]+X*pr0[1],pr0[2]))
    ql=ad(((a-r)*e*pr0[0]+(b-r)*X*pr0[1],(c-r)*pr0[2]))
    p2=slopes[3]
    p1=ad(sf(slopes[0],e),sf(slopes[1],X),(0,)+slopes[2],(0,X*pr0[3]-hp(r)))
    l1=ad(sf(slopes[0],(a-r)*e),sf(slopes[1],(b-r)*X),sf((0,)+slopes[2],c-r),(0,r*hp(r)),sf(k1,-1))
    F0=ad(pr(p2,(0,X),ql,ql),sf(pr(p1,ql,l1),-1),pr(pl,l1,l1))
    # Independently reconstitute the pre-cancellation polynomial at the exact field probe.
    if direct:
        bases=row((a,b,c,r),[(0,di(X*r**(k+1),k+1)) for k in range(1,5)])
        pp=ad(sf(bases[0],e),sf(bases[1],X),(0,)+bases[2])
        q0=ad(sf(bases[0],(a-r)*e),sf(bases[1],(b-r)*X),sf((0,)+bases[2],c-r))
        h=ad(pr(p2,q0,q0),sf(pr(p1,q0,l1),-1),pr(pp,l1,l1))
        assert h==mo((0,X),F0)
    assert len(P)==3 and len(F0)<=6
    return P,F0
def padded_det(P,F0):
    v=list(reversed(P+(0,)*(3-len(P))))
    w=list(reversed(F0+(0,)*(6-len(F0))))
    mat=[(0,)*i+tuple(v)+(0,)*(4-i) for i in range(5)]
    mat.extend((0,)*i+tuple(w)+(0,)*(1-i) for i in range(2))
    assert all(len(r)==7 for r in mat)
    return red(det_exact(mat) if direct else det_mod(mat))
def at(cs,x,p):
    v=0
    for a in cs[::-1]:v=(v*x+a)%p
    return v
for p in (1237,202751,202987):
    assert all(p%i for i in range(2,isqrt(p)+1)) and p>13 and 429%p
    roots=tuple(t for t in range(p) if at(D6,t,p)==0)
    assert len(roots)==6 and 0 not in roots and 1 not in roots
    assert tuple(red(429*t) for t in pr(*[(-a,1) for a in roots]))==tuple(t%p for t in D6)
    p3guards=[]
    for a,b,c in permutations(map(raw,roots),3):
        assert red(b-2*a) and red(2*b-a)
        x0=di(b**3*(b-2*a)*(c-a),12*(b-c)*(b-di(a,2)))
        P=initial(a,b,c,x0)[-1]
        assert P[-1]==0 and red(P[0])
        p3guards.append(red(P[0]))
    guards=[]; probe={}
    for a,b,c,r in permutations(map(raw,roots),4):
        q0=[u[0] for u in row((a,b,c,r),[(di(r**(j+1),j+1),) for j in range(1,5)])]
        assert all(red(t) for t in q0[:3])
        e=di(a**3,6)
        xs=di(-e*q0[0]*(c-a),(c-b)*q0[1])
        ys=di(e*q0[0]*(b-a),(c-b)*q0[2])
        C=red(evaluate(initial(a,b,c,xs)[-1],ys))
        assert C
        for x in range(1,22):
            res=padded_det(*coefficients(a,b,c,r,raw(x),q0))
            if res:
                guards.append((C,res))
                probe[x]=probe.get(x,0)+1
                break
        else:raise AssertionError(("identically zero determinant not ruled out",p,a,b,c,r))
    assert len(p3guards)==120 and len(guards)==360
    print(p,"120 quadratic-fibre guards; 360 both-fourth-zero guards and nonidentity probes;",
          "probe histogram",sorted(probe.items()),"products",prod(p3guards)%p,
          *(prod(t)%p for t in zip(*guards)))
