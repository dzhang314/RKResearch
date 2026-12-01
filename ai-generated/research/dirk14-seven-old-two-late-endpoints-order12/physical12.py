"""Literal restored endpoint transport and exact placement enclosures."""
from pathlib import Path
import sys
from flint import arb
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/"dirk14-seven-old-repeated-proper-donor"))
from physical import sig,jsig,push,old
from gates import I,J,num,solve,evaluate,D,prod,live
from rootbox import q,check,dot
Z,O=arb(0),arb(1)
sm=lambda xs:sum(xs,Z)

def build():
    TT,D0,fill=check()
    a,r,s,t,z,y=TT
    P,Hp,kap,S6,S7,Q,NS,F,R,lev,hy,hz=D0
    U=[arb(q(3,5)),arb(q(1,5)),a,r,s,t,*fill,z,y,O,-O]
    X=[(O+v)/2 for v in U];c=[O-v for v in X]
    ws=lambda u:evaluate(kap,u)/evaluate(D(Hp),u)
    bw=[ws(O)/2,ws(-O)/2]
    w=[Z,Z,*map(ws,U[2:11]),*bw]
    lam=3*(1-X[10])*(2-X[10])
    eta=(3-lam)/2
    H=[Z,Z,*[w[i]*evaluate(R,U[i])/evaluate(kap,U[i])for i in range(2,11)],w[11]/12,Z]
    Dt=[Z]*13;Dt[11]=w[11]/6
    assert (H[10]/w[10]-hy).contains(0) and (H[9]/w[9]-hz).contains(0)
    A_s=-dot(F[2],R)/(lev*evaluate(Q[2],s))
    A_r=-dot(F[3],R)/(lev*evaluate(Q[3],r))
    M=[[Z]*(i+1)for i in range(13)]
    M[4][3],M[4][4]=A_r,A_s
    p0=prod([-O,Z,O],[-a,O])
    Ee=[[Z]*j+p0 for j in range(4)]
    nu=[num(S7,J(p))for p in Ee]
    SD=D(S7)
    for i in (*range(5,11),12):
        k=min(i-2,4)
        A=[[evaluate(v,U[j])for j in range(3,3+k)]for v in Ee[:k]]
        Ls=evaluate(S7,s)/((s-U[i])*evaluate(SD,U[i]))
        Yv=[evaluate(p,U[i])/evaluate(SD,U[i])-Ls*(A_r*evaluate(f,r)+A_s*evaluate(f,s))
            for p,f in zip(nu,Ee)]
        M[i][3:3+k]=[u[0]for u in solve(A,[[v]for v in Yv[:k]])]
        if i==5:
            assert (dot(M[i][3:6],[evaluate(Ee[3],U[j])for j in range(3,6)])-Yv[3]).contains(0)
    M[11][11]=M[12][11]=w[11]/2
    for j in range(3,11):M[11][j]=6*H[j]
    # For every ordinary column, put the exact moment residual in the last
    # three proper rows and X=0, after the X=1 coefficient was prescribed.
    keep=[8,9,10,12]
    V=[[X[i]**p for i in keep]for p in range(4)]
    for j in range(3,11):
        targets=[w[j]*X[j]**(p+1)/(p+1)+(lam*H[j]if p==3 else Z)for p in range(4)]
        rhs=[b-sm(M[i][j]*X[i]**p for i in range(j,13))for p,b in enumerate(targets)]
        for i,d in zip(keep,solve(V,[[u]for u in rhs])):
            if i>=j:M[i][j]+=d[0]
            else:assert d[0].contains(0)
    N=[[Z]*(i+1)for i in range(13)]
    sigs=[sig(cc)for cc in c]
    A=list(map(list,zip(*sigs[:3])))
    for i in range(2,13):
        N[i][3:]=[m/w[i]for m in M[i][3:]]
        b=[tar-dot(N[i][3:],[S[j]for S in sigs[3:i+1]]) for j,tar in enumerate(jsig(c[i]))]
        N[i][:3]=[t[0]for t in solve(A,[[v]for v in b])]
    defects=[]
    for p in range(7):
        Dj=[v-w0*x**(p+1)/(p+1)for v,w0,x in zip(push(N,[w0*x**p for w0,x in zip(w,X)]),w,X)]
        defects.append(Dj)
        for f in Ee:
            assert dot(Dj,[Z,Z,*[evaluate(f,x)for x in U[2:]]]).contains(0)
        for v in zip(*sigs):assert dot(Dj,v).contains(0)
    assert all(v.contains(0)for d0 in defects[:2]for v in d0)
    assert all((v-d).contains(0)for v,d in zip(defects[2],Dt))
    H0=push(N,defects[2])
    assert all((v-h).contains(0)for v,h in zip(H0,H))
    assert all((v-lam*h-eta*d).contains(0)for v,h,d in zip(defects[3],H0,Dt))
    for p in range(6):
        v=[Z,Z,*[(x*x-O)*x**p for x in U[2:]]]
        assert dot(H0,v).contains(0) and dot(defects[3],v).contains(0)
    for f in (H0,defects[3]):
        G=push(N,f)
        assert all(dot(G,[Z,Z,*[evaluate(v,u)for u in U[2:]]]).contains(0)for v in Ee)
        assert all(dot(G,v).contains(0)for v in zip(*sigs))
    print("Literal endpoint raw rows: actual D0=D1=0, local D2 at X=1, H=N^T D2, D3 tie and both unpadded Z7 actions.",flush=True)
    return N,c,X,w,bw,defects
