"""Genuine old-only cubic: pay on scalar cells, not on the early Euler copy."""
from itertools import combinations,product
from math import prod
from pathlib import Path
import os
import sys
from hashlib import sha256
base=Path(os.environ.get('RK_RESEARCH_DIR',str(Path(__file__).resolve().parent.parent)))
src=base/'erk12-f8-twelve-scalar-degreefive-eleven'/'kernel.py'
assert sha256(src.read_bytes()).hexdigest()=='da62cf2281122e6885a635b75d8d5a0ad85164797ab36db84f5299f4e153da36'
sys.path.insert(0,str(src.parent))
from kernel import *


def Vold(labels,gamma,Q):
    # This first donor is the actual OLD Euler row, not the late scalar at Y=1.
    y=[Q(1),*labels]
    r=[Q(0),*[Q(1)/c for c in gamma]]
    return [[v**j for v in y] for j in (1,2,3)]+[
        [d*v**j for v,d in zip(y,r)] for j in (0,1,2)]+[[Q(1)]+[Q(0)]*len(labels)]


def selected(A,Q):
    n=len(A[0])
    for I in combinations(range(len(A)),n):
        try:
            solve([A[i] for i in I],[Q(0)]*n)
            return I
        except (ZeroDivisionError,ValueError,OverflowError):
            pass
    raise ValueError('actual donor rank')


def accepted(A,ix,rhs):
    return solve([A[i] for i in ix],[rhs[i] for i in ix])


def aliases(A,P,Q,audit):
    idx=selected(A,Q)
    out=[]
    for j,col in enumerate(A):
        if j in idx: continue
        ys=solve(list(zip(*(A[i] for i in idx))),col)
        c=[Q(0)]*len(A)
        c[j]=Q(1)
        for i,z in zip(idx,ys):c[i]=-z
        for w in zip(*A):audit(dot(c,w,Q(0)))
        I=[Q(0),Q(0),c[0]/2,c[1]/3,c[2]/4]
        J=[Q(0)]*4
        for u,p in zip(c,P):
            J=add(J,scale(p,-u),Q(0))
        out.append((I,J))
    return idx,out


def ratio(w,al,Q,live):
    x,y=max([(ev(p,w,Q(0)),ev(q,w,Q(0))) for p,q in al],key=lambda z:abs_bound(z[0]))
    live(x);live(y)
    return y/x


def paid(params,Q,audit=lambda x:None,live=lambda x:None):
    s,u,t,v,gu,gt,gv,k,f0,f1,e2,last=params
    Z,O=Q(0),Q(1)
    D=[(k-O)/2,-k/2]
    F=[f0,f1]
    live(f0+f1);live(k)
    Y=[];C=[];G=[]
    Dd=lambda y,c:ev(D,y,Z)/c
    H=lambda y,c:Dd(y,c)*ev(F,y,Z)
    # Original first physical cubic constraint (Ld)_s = - tap_old/2.
    gs=-4*ev(D,s,Z)*(ev(F,s,Z)+O/2)/s**2
    D0=Dd(s,gs)
    G.append([s**2/2+D0]);Y+=[s];C+=[gs]
    y=[O,s];d=[-O/2,D0]
    G.append(solve([y,d],[u**2/2+Dd(u,gu), H(u,gu)]));Y+=[u];C+=[gu]
    # The three first nonconstant actual inputs are Y,Y²,d, not a phantom scalar alone.
    y=[O,*Y];d=[-O/2,*[Dd(q,c) for q,c in zip(Y,C)]]
    # At s,u, powers for LY² use exact square (one at old; s² at preceding scalar).
    E=add(interp(Y,[(dot(r,[q*q for q in y[:len(r)]],Z)-w**3/3)*c
                     for r,w,c in zip(G,Y,C)],Q),scale(nodal(Y,Q),e2),Z)
    live(ev(E,O-O/k,Z))
    def first(Y,C,y,c):
        bank=[[O,*Y],[O,*[z*z for z in Y]],[-O/2,*[Dd(z,g) for z,g in zip(Y,C)]]]
        rhs=[y*y/2+Dd(y,c),y**3/3+ev(E,y,Z)/c,H(y,c)]
        return bank,rhs
    a,b=first(Y,C,t,gt)
    G.append(solve(a,b));Y+=[t];C+=[gt]
    a,b=first(Y,C,v,gv)
    G.append(solve([r[:3] for r in a],[x-last*r[3] for x,r in zip(b,a)])+[last]);Y+=[v];C+=[gv]
    for r,y,c in zip(G,Y,C):
        for j,s0 in enumerate(first(Y[:len(r)-1],C[:len(r)-1],y,c)[0]):
            audit(dot(r,s0,Z)-first(Y[:len(r)-1],C[:len(r)-1],y,c)[1][j])
    V=Vold(Y,C,Q)
    P=[D,E,interp(Y,[(dot(r,V[2],Z)-y**4/4)*c for y,c,r in zip(Y,C,G)],Q)]
    P += [interp(Y,[c*dot(r,V[j],Z) for c,r in zip(C,G)],Q) for j in (3,4,5,6)]
    # Primitive of d = R*D minus the unblended old Euler read.
    lhs=add(add(scale(P[3],D[0]),scale(P[4],D[1]),Z),scale(P[6],-O/2),Z)
    for z in add(lhs,scale(mul(D,F,Z),-O),Z):audit(z)
    idx,AA=aliases(V,P,Q,audit)
    assert len(AA)==2
    I,J=AA[0];I2,J2=AA[1]
    c=add(mul(I,J2,Z),scale(mul(I2,J,Z),-O),Z)
    h=quo(c,[Z,Z]+nodal(Y,Q),Q,audit)
    assert len(h)==2
    live(h[1])
    w=-h[0]/h[1]
    c=ratio(w,AA,Q,live)
    g=accepted(V,idx,target(P,w,c,Q))
    original(g,V,P,w,c,Q,audit)
    Y+=[w];C+=[c];G+=[g]
    for a,b in combinations([Z,O,*Y],2):live(a-b)
    V=Vold(Y,C,Q)
    idx,AL=aliases(V,P,Q,audit)
    assert len(AL)==1
    return Y,C,G,P,idx,AL,F


def extend(B,Q,later,alpha,ctype,audit=lambda x:None,live=lambda x:None):
    Y,C,G,P,idx,AL,F=B
    Y=list(Y);C=list(C);G=list(G)
    for y in later:
        V=Vold(Y,C,Q)
        t,alt=aliases(V,P,Q,audit)
        c=ratio(y,alt,Q,live) if alt else ctype(y)
        g=accepted(V,t,target(P,y,c,Q))
        original(g,V,P,y,c,Q,audit)
        Y+=[y];C+=[c];G+=[g]
    # Same physical fold needs no reverse row-profile equality.
    V=Vold(Y,C,Q)
    idx=selected([r[:7]for r in V],Q)
    c=alpha
    g=accepted([r[:7]for r in V],idx,target(P,Q(1),c,Q))+[Q(0)]*(len(Y)-6)
    original(g,V,P,Q(1),c,Q,audit)
    return Y+[Q(1)],C+[c],G+[g],P,F


def raw_words(B,Q):
    Y,C,G,P,F=B
    Z,O=Q(0),Q(1)
    # True incoming rows: positive/negative signed old pairs give the same words.
    Y0=[Z,O,Z,O,Z,*Y]
    rows=[[],[O],[],[O],[]]
    rows+=[[y-sum(g,Z),g[0],Z,Z,Z,*g[1:]]for y,g in zip(Y,G)]
    assert all(len(r)<=i and sum(r,Z)==y for i,(r,y)in enumerate(zip(rows,Y0)))
    D=P[0]
    W={"":([O]*len(rows),O,[Z])}
    subst={1:0,2:1,3:2}
    for n in range(1,5):
        for v in product("LY",repeat=n):
            v="".join(v)
            r,c,co=W[v[1:]]
            if v[0]=='Y':out=([y*b for y,b in zip(Y0,r)],c,[Z,*co])
            elif n==1:out=([sum(row,Z)for row in rows],O,[Z])
            else:
                q=add(scale(P[subst[n-1]],c),scale(P[6],r[1]-c),Z)
                for i,a in enumerate(co):
                    if a:
                        q=add(q,scale(P[i+3],a),Z)
                out=([dot(g,r,Z)for g in rows],c/n,q)
            W[v]=out
            vals,c,co=out
            assert all(not x for x in co[n:])
            assert all(vals[5+i]==c*y**n+ev(co,y,Z)/g for i,(y,g) in enumerate(zip(Y,C)))
            assert vals[1]==vals[3]
    def z(v,f=None):
        # d=LY−YY/2; contrast z=Ld−F(Y)d.
        def r(t):return W[t][0][v]
        d=r('LY')-r('YY')/2
        return (r('LLY')-r('LYY')/2)-ev(F,Y0[v],Z)*d
    assert z(1)==(F[0]+F[1])/2 and z(1)!=0 and z(1)==z(3)
    assert all(not z(i)for i in (0,2,*range(4,len(rows))))
    assert 1==Y[-1] and W['LLY'][0][-1]-W['LYY'][0][-1]/2 != 0
    print('old-a/L same clock, actual contrast first cubic:',z(1),'fourth primitive is live old-a tap')
    print('all',len(W),'literal words through four at',len(Y),'actual local scalar rows; no physical cardinal claim')
    return W


if __name__=='__main__':
    from flint import fmpq as Q
    p=list(map(Q,('-3/20','-4/5','-13/20','-21/20','-4/5','-11/20','-1/4',
                   '-5/4','7/20','3/5','3/4','3/4')))
    def audit(x):
        assert not x,x
    def live(x):
        assert x
    A=paid(p,Q,audit,live)
    B=extend(A,Q,[Q(7,10)],Q(1),lambda y:Q(2,7),audit,live)
    assert B[0]==list(map(Q,('-3/20','-4/5','-13/20','-21/20',
                            '479918121/28911848044','7/10','1')))
    for t,u in combinations([Q(0)]+B[0],2):
        assert t!=u
    raw_words(B,Q)
    print('fixed exact rational source; full seven-column donor rank before L')
