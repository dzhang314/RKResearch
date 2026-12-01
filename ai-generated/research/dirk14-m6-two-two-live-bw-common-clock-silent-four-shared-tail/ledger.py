#!/usr/bin/env python3
"""Rational tests of the physical shared-clock returns and d-only compensation."""
from fractions import Fraction as Q
from itertools import product
from math import prod
from sys import argv

direct=argv[1]=="direct"
def inv(A,b):
    C=[[Q(t) for t in row]+[Q(v)] for row,v in zip(A,b)]
    n=len(C)
    for i in range(n):
        j=next(j for j in range(i,n) if C[j][i])
        C[i],C[j]=C[j],C[i]
        q=C[i][i]
        C[i]=[v/q for v in C[i]]
        for j in range(n):
            if i==j: continue
            q=C[j][i]
            C[j]=[v-q*w for v,w in zip(C[j],C[i])]
    return tuple(a[-1] for a in C)
def mul(A,B):
    return [[sum((a*b for a,b in zip(row,col)),Q(0)) for col in zip(*B)] for row in A]
def matvec(A,b):
    return tuple(sum((a*v for a,v in zip(row,b)),Q(0)) for row in A)
def ident(n): return [[Q(i==j) for j in range(n)] for i in range(n)]
def poly(a,x): return sum((v*x**j for j,v in enumerate(a)),Q(0))
def pmul(p,q):
    c=[Q(0)]*(len(p)+len(q)-1)
    for i,a in enumerate(p):
        for j,b in enumerate(q): c[i+j]+=a*b
    return tuple(c)
def hull(*roots):
    h=(Q(1),)
    for r in roots: h=pmul(h,(-r,Q(1)))
    return h
def prim(p,x): return sum((a*x**(j+1)/(j+1) for j,a in enumerate(p)),Q(0))
def cubic(a,b,c): return c*(a*a+b*b-4*a*b)+a*b*(a+b)
def phiclosed(a,b,x): return x**4/4-(a+b)*x**3/3+a*b*x*x/2
def det3(rows):
    (a,b,c),(d,e,f),(g,h,i)=rows
    return a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)
D=tuple(map(Q,(1,-27,225,-825,1485,-1287,429)))
def calcP(nodes,values):
    if not direct: return inv([[x**j for j in range(3)] for x in nodes],values)
    P=[Q(0)]*3
    for x,v in zip(nodes,values):
        H=hull(*(u for u in nodes if u!=x)); r=v/poly(H,x)
        P=[a+r*b for a,b in zip(P,H)]
    return tuple(P)
def install(rows,n):
    return [[rows[i][j] if i<len(rows) and j<len(rows[i]) else Q(0) for j in range(n)] for i in range(n)]

def compact(y,raw,b,d,r):
    keep=tuple(i for i in range(len(y)) if i!=1)
    pi=[[Q(i==j)-(d[i]/d[1] if j==1 else 0) for j in range(len(y))] for i in keep]
    E=[[Q(i==j) for j in keep] for i in range(len(y))]
    Mt=mul(mul(pi,raw),E)
    b0=matvec(pi,b); r0=matvec(pi,r)
    assert all(Mt[i][i]==raw[j][j] for i,j in enumerate(keep))
    return keep,pi,E,Mt,b0,r0
def actual_moment(row,y,b,d,i,k):
    image=sum((a*B*x**k for a,x,B in zip(row,y,b)),Q(0))
    return image==b[i]*y[i]**(k+1)/(k+1)+(d[i] if k==2 else 0)

def second_raw(v,s,b,d,Wv,Ws):
    b19,b18,b17,b16=b[:4]
    bi16=b16-b18*d[3]/d[1]
    k3=v**3/(6*s*(v-s))
    d3=v*(2*v-3*s)/(6*(v-s))
    a3=(b17*(v-k3-d3)/b19,b17*k3/b18,d3)
    a=v/s
    ra=a**3/(6*(a-1))
    if direct:
        rbx=-prim(hull(0,a,Q(1)),Q(1))/((a-1)*(a/2-1))
        tn,di=inv([[a,Q(1)],[a*a,Q(1)]],[Q(1,2)-rbx,Q(1,3)-rbx])
        t17,t16=tn*s*bi16/b17,di*s
        # Recover pivot and terminal taps through the original D2,D1.
        t18=(b16*s*s/2-t17*b17*v-t16*b16*s)/(b18*s)
        t19=(b16*s-t18*b18-t17*b17-t16*b16)/b19
    else:
        t17=s**3*bi16/(6*v*(s-v)*b17)
        t16=s*(s-v)/(2*(2*s-v))
        t18,t19=inv([[b18*s,Q(0)],[b18,b19]],[b16*s*s/2-t17*b17*v-t16*b16*s,b16*s-t17*b17-t16*b16])
        rbx=(2*a-1)/(6*(a-1)*(2-a))
    assert rbx==ra*Ws/Wv
    assert t17*b17/bi16==s**3/(6*v*(s-v))
    assert t16==s*(s-v)/(2*(2*s-v)) and t16
    a4=(t19,t18,t17,t16)
    return a3,a4

def repeat_raw(y,b,d,r,first,delta):
    n=len(y); s=y[1]; v=y[2]
    raw=install(first,n)
    keep,pi,E,M,bet,rt=compact(y,raw,b,d,r)
    rho=bet[3]/bet[2]
    om15,om16=d[4]/d[1],d[3]/d[1]
    shift=om15-rho*om16
    A19,A18,A17,A16=first[3]
    if direct:
        # Inverse same-clock similarity reconstruction from no causal taps in the sheared repeat.
        I=ident(n-1)
        Is=ident(n-1)
        I[3][2]=-rho; Is[3][2]=rho
        sheared=mul(mul(I,M),Is)
        sheared[3]=[Q(0)]*(n-1)
        sheared[3][3]=delta
        pre=mul(mul(Is,sheared),I)
        f19=pre[3][0]+om15*raw[1][0]
        f17,f16=pre[3][1],pre[3][2]
        f18=(b[4]*s*s/2-b[2]*v*f17-b[3]*s*f16-b[4]*s*delta)/(b[1]*s)
    else:
        f19=rho*A19+shift*first[1][0]
        f18=rho*A18+shift*(s/2-delta)
        f17=rho*A17
        f16=rho*(A16-delta)
    assert f17==rho*A17 and f16==rho*(A16-delta)
    assert f19-rho*A19==shift*first[1][0] and f18-rho*A18==shift*(s/2-delta)
    return (*first,(f19,f18,f17,f16,delta)),rho

cases=clocks=ordinary_ghost=signs=eigen=0
for s,v0,swap in product(map(Q,('-5/3','-1/2','1/7','1/3','2/5','3/2')),
                         map(Q,('-2','-3/4','1/5','2/5','1','3/2','3')),
                         (False,True)):
    if s==v0 or s in {0,1}: continue
    if not swap:
        v,z=s,v0
        if v==2*z or z==2*v: continue
        A,B=v,z
        h=A*A+B*B-4*A*B
        if not h: continue
        C=-A*B*(A+B)/h
        if C in {0,1,A,B}: continue
        s,v0,z0=C,A,B
    else:
        A,B=v0,s
        if A==2*B or B==2*A: continue
        h=A*A+B*B-4*A*B
        if not h: continue
        C=-A*B*(A+B)/h
        if C in {0,A,B}: continue
        z0=C
    assert cubic(A,B,C)==0
    yvals=(A,B,C)
    xvals=tuple(1-c for c in yvals)
    if not all(poly(D,x) for x in xvals): continue
    p=hull(0,A,B)
    phis=tuple(prim(p,y) if direct else phiclosed(A,B,y) for y in yvals)
    assert all(phis) and phis==tuple(prim(p,y) for y in yvals)
    assert det3([(prim(p,y),y*prim(p,y),prim((Q(0),*p),y)) for y in yvals])==0
    P=calcP(xvals,tuple(poly(D,x)/V for x,V in zip(xvals,phis)))
    assert all(poly(P,x)*p0==poly(D,x) for x,p0 in zip(xvals,phis))
    wv=poly(D,1-v0)/poly(P,1-v0)
    ws=poly(D,1-s)/poly(P,1-s)
    if swap:
        assert ws/wv==s**3*(2*v0-s)/(v0**3*(2*s-v0))
    clocks+=1
    if not swap: continue   # Its first two literal raw moments were checked by the pinned exterior proof.
    v=v0
    # Original physical reverse order: [19,18,17,16,15,14,3].
    y=(Q(0),s,v,s,s,z0,s)
    n=len(y); group=(1,3,4,6)
    for uvalues,k,lam,gamma,nu,delta in (
            ((0,-2,3,5),0,2,-3,1,Q(0)),
            ((0,8,-1,3),0,-2,2,-1,Q(4,9)),
            ((-4,2,-1,5),1,1,4,3,Q(1,3)),
            ((3,-2,5,-4),1,-3,2,4,Q(-4,3))):
        uu=[Q(0)]*n
        for j,x in zip(group,uvalues): uu[j]=Q(x)
        ed=[Q(0)]*n
        for j in group: ed[j]=1/prod(uu[j]-uu[k1] for k1 in group if k1!=j)
        assert all(sum(ed[j]*uu[j]**m for j in group)==0 for m in (0,1,2))
        d=tuple(ed)
        chi=Q(6)/s**3
        kappa=chi*uu[1]
        b0=[Q(1,56),chi*d[1],Q(-3,7),Q(0),Q(0),Q(2,5),Q(0)]
        if k:
            for j in group: b0[j]=kappa*d[j]/uu[j]
        b=tuple(b0)
        assert all(b[j]*uu[j]==kappa*d[j] for j in range(n))
        W=(Q(0),ws+nu*uu[1],wv,ws+nu*uu[3],ws+nu*uu[4],phis[2],ws+nu*uu[6])
        r=tuple((B*w-gamma*d0)/lam for B,w,d0 in zip(b,W,d))
        raw17,raw16=second_raw(v,s,b,d,wv,ws)
        first=((Q(0),),(b[1]*s/(2*b[0]),s/2),raw17,raw16)
        rows,rho=repeat_raw(y,b,d,r,first,delta)
        assert all(actual_moment(rows[i],y,b,d,i,k1) for i in range(len(rows)) for k1 in (0,1,2))
        raw=install(rows,n)
        keep,pi,E,M,bet,r0=compact(y,raw,b,d,r)
        assert all(bet[keep.index(j)] and lam*r0[keep.index(j)]==ws*bet[keep.index(j)] for j in group if j!=1)
        sh=ident(n-1); si=ident(n-1)
        first_shared=keep.index(3)
        for j in group:
            if j in {1,3}: continue
            jj=keep.index(j)
            sh[jj][first_shared]=-bet[jj]/bet[first_shared]; si[jj][first_shared]=-sh[jj][first_shared]
        assert mul(sh,si)==ident(n-1)
        after=mul(mul(sh,M),si)
        bb=matvec(sh,bet); rr=matvec(sh,r0)
        assert all(after[i][i]==raw[j][j] for i,j in enumerate(keep))
        assert all(after[keep.index(4)][j]==0 for j in range(keep.index(4)))
        assert not bb[keep.index(4)] and not rr[keep.index(4)]
        if not k:
            assert all(not b[j] for j in group if j!=1)
            assert all(bet[keep.index(j)] for j in group if j!=1)
            ordinary_ghost+=1
        else:
            assert all(b[j] for j in group)
            signs+=1
        # Double-return eigenline: recover the rest of the local couplings at the pivot
        # and check the literal A action on distinct node values, not merely pooled reads.
        Z=tuple(u*(u-uu[6]) for u in uu)
        assert Z[6]==0 and Z[4]
        assert sum((B*z for B,z in zip(b,Z)),Q(0))==0
        assert sum((d0*z for d0,z in zip(d,Z)),Q(0))==0
        # N is the actual reverse transpose; remaining matrix rows are later
        # than the tracked support except raw3, where Z already vanishes.
        AZ=matvec(list(zip(*raw)),Z)
        assert AZ==tuple(delta*z for z in Z)
        cases+=1; eigen+=1
print(f"three-clock cubic and projective P controls, both placements = {clocks}")
print(f"four raw signed compensations, physical taps and preserved diagonals = {cases}")
print(f"raw ordinary ghost controls / fully live signed controls = {ordinary_ghost}/{signs}")
print(f"genuine four-amplitude double-return eigenline arithmetic = {eigen}")
print("Arbitrary signed chronology, lower degree payments, and finite/infinity guards are mathematical premises; no stage-bound claim.")
