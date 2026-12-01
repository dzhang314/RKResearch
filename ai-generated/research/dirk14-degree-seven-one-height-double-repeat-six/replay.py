"""Both real two-repeat polar embeddings and the exact next contact."""
from math import prod
from runpy import run_path
from pathlib import Path
from sympy import QQ, sqrt
from sympy.polys.fields import field
from sympy.polys.rings import ring
base=Path(__file__).resolve().parent.parent
census=run_path(str(base/"dirk14-degree-seven-one-height-polar-quiet-six/replay.py"))["census"]

def fixture(F,K,r,delta):
    Z,O=F.zero,F.one
    P,t=ring("t",F)
    def ev(p,u):
        return sum((a*(u**j if j else O)for (j,),a in p.items()),Z)
    def J(p,u):
        return sum((a*u**(j+1)/(j+1)for (j,),a in p.items()),Z)
    def ip(xs,ys):
        return sum((a*prod((t-w)/(u-w)for w in xs if w!=u)for u,a in zip(xs,ys)),P.zero)
    def cards(xs):
        return [prod((t-w)/(u-w)for w in xs if w!=u)for u in xs]
    def dot(a,b):
        return sum((x*y for x,y in zip(a,b)),Z)
    assert r*r-3*r+1==Z
    H=O/6
    B=3*(r-1)*(r-2)
    gamma=(r-O/2)/B
    z=r+1
    gz=O*5/36-O*5*r/12
    gr=r**3/(36*(r-1))
    gp=gamma*delta
    assert len(set([Z,O,r,z]))==4 and gp!=Z and gr!=Z and gz!=Z and delta!=Z
    X=[Z,O,r,O,z]
    G=[Z,Z,gr,gp,gz]
    Hs=[Z,H,Z,H+delta,Z]
    A=[[Z],[O/2,O/2],[J(v,r)for v in cards([Z,O,r])]]
    wrep=O/2+H/(r-1)+gamma
    wr=delta/(r*(r-1))
    w1=O/2-delta/(r-1)
    A.append([O-w1-wr,w1-wrep,wr,wrep])
    b=[J(v,z)+B*gz*v.get((3,),Z)for v in cards([Z,O,r,z])]
    b0,b1,br,bz=b
    wp=(gz-H*b1)/delta
    A.append([b0,b1-wp,br,wp,bz])
    def mono(j):
        return [u**j if j else O for u in X]
    def diff(j,i):
        return dot(A[i],mono(j))-X[i]**(j+1)/(j+1)
    T4=ip([r,O],[(diff(4,i)-9*Hs[i]/5)/G[i]for i in (2,3)])
    R0=ip([r,O],[dot(A[i],G)/G[i]for i in (2,3)])
    T5=ip([r,O,z],[(diff(5,i)-2*Hs[i])/G[i]for i in (2,3,4)])
    R1=ip([r,O,z],[dot(A[i],[u*v for u,v in zip(X,G)])/G[i]for i in (2,3,4)])
    c0,c1,cr,cz=[J(p,z)for p in cards([Z,O,r,z])]
    assert (r-z)*cr*gr-(1-z)*gamma*H*c1==Z
    fold=-H*c1/delta
    last=-(cr*gr+fold*gp)/gz
    A.append([c0,c1-fold,cr,fold,last,cz-last])
    X=X+[z]; G=G+[Z]; Hs=Hs+[Z]
    for i in range(6):
        assert diff(0,i)==diff(1,i)==Z and diff(2,i)-Hs[i]==Z
        assert diff(3,i)-3*Hs[i]/2-B*G[i]==Z and diff(4,i)-9*Hs[i]/5-G[i]*ev(T4,X[i])==Z
        assert diff(5,i)-2*Hs[i]-G[i]*ev(T5,X[i])==Z
        assert dot(A[i],Hs)-Hs[i]/2-G[i]==Z
        assert dot(A[i],G)-G[i]*ev(R0,X[i])==Z
        assert dot(A[i],[u*v for u,v in zip(X,G)])-G[i]*ev(R1,X[i])==Z
    return locals()


if __name__=="__main__":
    K=QQ.algebraic_field(sqrt(5))
    for sign in (1,-1):
        rr=K.from_sympy((3+sign*sqrt(5))/2)
        F,delta=field("delta",K)
        d=fixture(F,K,F(rr),delta)
        assert d["A"][-1][-1]==F.zero and d["A"][-1][-2]-d["z"]/12==F.zero
        print("Embedding %+d: original scalar P5 and three marked outputs exactly paid at the genuine quiet sixth, with moving first-repeat height."%sign)
        k=fixture(K,K,rr,-K.one/6)
        census(K,k)
        assert k["X"][1]==k["X"][3] and k["Hs"][1]!=k["Hs"][3]
        assert k["X"][4]==k["X"][5] and k["G"][4]!=k["G"][5]
        assert 0 not in (bool(k["A"][-1][3]),bool(k["A"][-1][4]))
        print("Embedding %+d: two genuine physical same-clock pairs, row rank six and all 85 original rooted profiles with rank sequence 0/1/2/3/4."%sign)
