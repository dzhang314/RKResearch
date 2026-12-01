"""Exact fifth polar square and genuine first quiet repeated pseudo sixth."""
from functools import cache
from itertools import combinations_with_replacement,product
from math import prod
from sympy import QQ, Rational, sqrt
from sympy.polys.fields import field
from sympy.polys.rings import ring
from sympy.polys.matrices import DomainMatrix

def fixture(F,K,r,k):
    k=k if F is K else F(k)
    O,Z=F.one,F.zero
    P,t=ring("t",F)
    def ev(p,u):
        return sum((a*(u**j if j else O)for (j,),a in p.items()),Z)
    def J(p,u):
        return sum((a*u**(j+1)/(j+1)for (j,),a in p.items()),Z)
    def ip(xs,ys):
        return sum((a*prod((t-w)/(u-w)for w in xs if w!=u)for u,a in zip(xs,ys)),P.zero)
    def cards(xs):
        return [prod((t-w)/(u-w)for w in xs if w!=u)for u in xs]
    H=O/6
    z=k*r
    v=r+z
    assert k*k-3*k+1==Z and r*r-4*r*z+z*z==-r*z
    X=[Z,O,r,z,v]
    assert len(set(X))==5 and all(k0!=Z for k0 in (r,z,2*z-r,z-2*r,v))
    B=3*(r-1)*(r-2)
    gr=r**3/(36*(r-1))
    gz=-z**3*(z-2*r)/(36*(2*z-r)*(r-1))
    assert gr!=Z and gz!=Z
    G=[Z,Z,gr,gz]
    Hs=[Z,H,Z,Z,Z]
    Ar=[J(p,r)for p in cards(X[:3])]
    Az=[J(p,z)+B*gz*p.get((3,),Z)for p in cards(X[:4])]
    A=[[Z],[O/2,O/2],Ar,Az]
    def dot(a,b):
        return sum((x*y for x,y in zip(a,b)),Z)
    def mono(j):
        return [x**j if j else O for x in X]
    def d(j,i):
        return dot(A[i],mono(j))-X[i]**(j+1)/(j+1)
    T4=ip([r,z],[d(4,i)/G[i]for i in (2,3)])
    R0=ip([r,z],[dot(A[i],G)/G[i]for i in (2,3)])
    ca=cards(X)
    A0=[J(p,v)for p in ca]
    W=[p.get((3,),Z)*B+p.get((4,),Z)*ev(T4,v)for p in ca]
    assert A0[1]==Z and O-H*W[1]==Z
    q2=W[4]
    q1=A0[4]+W[2]*gr+W[3]*gz-ev(R0,v)
    q0=A0[2]*gr+A0[3]*gz
    assert q2!=Z and q1*q1-4*q2*q0==Z
    gv=-q1/(2*q2)
    assert gv!=Z and q2*gv*gv+q1*gv+q0==Z
    assert q2*v!=Z
    G.append(gv)
    A.append([a+gv*b for a,b in zip(A0,W)])
    T5=ip(X[2:],[d(5,i)/G[i]for i in range(2,5)])
    R1=ip(X[2:],[dot(A[i],[x*g for x,g in zip(X,G)])/G[i]for i in range(2,5)])
    assert d(4,4)-gv*ev(T4,v)==Z
    assert dot(A[4],Hs)-gv==Z and dot(A[4],G)-gv*ev(R0,v)==Z

    # Sixth is actually quiet: split the reference scalar integral at v.
    assert dot(A0,mono(5))-v**6/6==Z
    assert dot(A0,[(x-v)*g for x,g in zip(X,G)])==Z
    pay=-dot(A0[:4],G[:4])/gv
    assert pay-v/12==Z and A0[4]-pay==Z
    A.append(A0[:4]+[pay,A0[4]-pay])
    X=X+[v]
    G=G+[Z]
    Hs=Hs+[Z]
    assert [len(row)for row in A]==list(range(1,7))
    assert all(d(0,i)==Z and d(1,i)==Z and d(2,i)-Hs[i]==Z for i in range(6))
    assert all(d(3,i)-3*Hs[i]/2-B*G[i]==Z for i in range(6))
    assert all(d(4,i)-9*Hs[i]/5-G[i]*ev(T4,X[i])==Z for i in range(6))
    assert all(d(5,i)-2*Hs[i]-G[i]*ev(T5,X[i])==Z for i in range(6))
    assert all(dot(a,Hs)-h/2-g==Z for a,h,g in zip(A,Hs,G))
    assert all(dot(a,G)-g*ev(R0,x)==Z for a,g,x in zip(A,G,X))
    assert all(dot(a,[u*v0 for u,v0 in zip(X,G)])-g*ev(R1,x)==Z for a,g,x in zip(A,G,X))
    return locals()

def census(F, data):
    A,X,hh,gg=(data[k]for k in ("A","X","Hs","G"))
    O,Z=F.one,F.zero
    def rank(rows):
        return DomainMatrix(rows,(len(rows),len(rows[0])),F).rank()
    def c(i,j):
        return X[i]**j if j else O
    feature=[[c(i,j)for j in range(8)]+[hh[i],gg[i],c(i,1)*gg[i]]for i in range(6)]
    assert rank(feature)==6 and X[4]==X[5] and gg[4]!=Z and gg[5]==Z
    @cache
    def parts(n,k=1):
        return [()] if not n else [(j,*p) for j in range(k,n+1)for p in parts(n-j,j)]
    vals,fac,levels=[],[],[[]]
    roots=[[]for _ in range(8)]
    for n in range(1,8):
        levels.append([])
        for pat in parts(n-1):
            for forest in product(*[combinations_with_replacement(levels[k],pat.count(k))for k in sorted(set(pat))]):
                children=[j for group in forest for j in group]
                q=n*prod(fac[j]for j in children)
                v=[prod((vals[j][i]for j in children),start=O)for i in range(6)]
                e=[u-O*n/q*c(i,n-1)for i,u in enumerate(v)]
                assert e[0]==e[5]==Z
                for m in range(n,8):roots[m].append(e)
                levels[n].append(len(fac))
                fac.append(q)
                vals.append([sum((a*b for a,b in zip(row,v)),Z)for row in A])
    assert len(fac)==85
    assert [rank(roots[n])for n in range(3,8)]==[0,1,2,3,4]
    powers=[hh]+[[p*c(i,j)for i,p in enumerate(gg)] for j in range(3)]
    assert rank(roots[5]+powers[:2])==2
    assert rank(roots[6]+powers[:3])==3
    assert rank(roots[7]+powers)==4


if __name__=="__main__":
    K=QQ.algebraic_field(sqrt(5))
    for sign in (1,-1):
        S=K.from_sympy(sign*sqrt(5))
        k=K.from_sympy((3+sign*sqrt(5))/2)
        F,r=field("r",K)
        d=fixture(F,K,r,k)
        assert d["q2"]-3*F(S)*(1-r)/(5*r*r)==F.zero
        assert d["gv"]-5*(1+F(S))*r**3/(72*(r-1))==F.zero
        print("Embedding %+d: original undivided fifth quadratic square, nonzero marked fifth, and exact causal quiet sixth P5 and three marked reads."%sign)
        fixed=fixture(K,K,K.from_sympy(Rational(1,3)),k)
        census(K,fixed)
        assert fixed["X"][3]==(3*K.one+S)/6
        assert fixed["X"][4]==(5*K.one+S)/6
        assert fixed["A"][-1][-2]==(5*K.one+S)/72
        assert fixed["A"][-1][-1]==K.zero
        print("Embedding %+d: exact literal six rows, actual nonflat same-clock pair, feature rank six, and all 85 rooted profiles with ranks 0/1/2/3/4."%sign)
