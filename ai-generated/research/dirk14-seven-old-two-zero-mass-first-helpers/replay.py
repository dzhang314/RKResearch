"""Actual 20 stages, two raw zero-weight helpers, and three restore modes."""
from fractions import Fraction
import importlib.util
from pathlib import Path

HERE=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location(
    "old",HERE.parent/"dirk14-seven-old-two-proper-repeats-p4/replay.py")
old=importlib.util.module_from_spec(spec)
spec.loader.exec_module(old)
K,R,X,Z,O=old.K,old.R,old.X,old.Z,old.O
val,J,q,dot,solve,rank=old.val,old.J,old.q,old.dot,old.solve,old.rank


def build():
    co,ho,Ao,D=old.named()
    input_q=[dot(w,[z**4 for z in co])-x**5/5 for w,x in zip(Ao,co)]
    input_s=[dot(w,[z*h for z,h in zip(co,ho)])for w in Ao]
    sig=[X**5-D([z**5 for z in co]),D(input_q),D(input_s)]
    assert rank([[p.get((j,),Z)for j in range(6)]for p in sig])==3
    assert all(val(p,Z)==val(p,O)==J(p,O)==Z for p in sig)

    active=[Z,O,q(3,5),*[q(k,20)for k in (1,2,3,5,6,7,9,13,15)]]
    assert len(active)==12
    M=old.prod(X-z for z in active)
    assert J(M,O)
    move=J(X*M,O)/J(M,O)
    active.append(move)
    assert len(set(active))==13
    assert J(M*(X-move),O)==Z
    assert all(v not in co[1:6] for v in active[2:])
    ww=[J(p,O)for p in old.cards(active)]
    assert all(ww) and all(dot(ww,[old.power(z,j)for z in active])==
                           O/(j+1)for j in range(14))

    cl=[q(1,5),q(2,5),*active[2:]]
    assert len(cl)==13 and len(set(cl))==13 and not(set(co)&set(cl))
    # The two first-forward rows restore no modes. They are actual
    # causal helpers and carry zero output weight, not removed rows.
    Q=[[val(p,x)for x in cl[:3]]for p in sig]
    assert rank(Q)==3
    assert rank([[J(p,x)for p in sig]for x in cl[:2]])==2
    N=[[Z],[Z,Z]]
    for i,x in enumerate(cl[2:],2):
        self0=O-x if i>=3 else Z
        r=solve(Q,[J(p,x)-self0*val(p,x)for p in sig])
        r=r if i==2 else r+[Z]*(i-3)+[self0]
        assert len(r)==i+1
        assert all(dot(r,[val(p,v)for v in cl])==J(p,x)for p in sig)
        N.append(r)
    b=[ww[0],Z,Z,Z,Z,Z,ww[1],Z,Z,*ww[2:]]
    c=[*co,*cl]
    assert len(c)==len(b)==20
    assert sum(1 for z in b if z)==13 and b[7]==b[8]==Z
    d0=[sum((b[7+i]*N[i][j]for i in range(j,len(N))),Z)-b[7+j]*(O-x)
        for j,x in enumerate(cl)]
    assert not any(d0[3:])
    assert all(not dot(d0,[val(p,x)for x in cl])for p in sig)
    assert not any(d0)

    dec=[D([O if i==j else Z for i in range(7)])for j in range(7)]
    A=Ao+[[J(p,x)-dot(r,[val(p,y)for y in cl])for p in dec]+r
          for x,r in zip(cl,N)]
    assert all(len(row)==i+1 for i,row in enumerate(A))
    assert [sum(row,Z)for row in A]==c
    assert all(sum((b[i]*A[i][j]for i in range(j,len(A))),Z)==b[j]*(O-c[j])
               for j in range(len(A)))
    for j in range(14):
        assert dot(b,[old.power(x,j)for x in c])==O/(j+1)

    tree,sz=old.trees(8)
    assert [len(p)for p in tree[1:]]==[1,1,2,4,9,20,48,115]
    v={():[O]*20}; ff={():Fraction(1)}
    helper=[]
    for i in range(1,9):
        for t in tree[i]:
            if t:
                vv=[O]*20; f=Fraction(1)
                for u in t:
                    vv=[x*dot(r,v[u])for x,r in zip(vv,A)]
                    f*=ff[u]/sz[u]
                v[t],ff[t]=vv,f
            f=K.convert(ff[t]); exact=[f*old.power(x,i-1)for x in c]
            if i<=6:
                assert v[t][7:]==exact[7:]
                p=X**(i-1)*f-D(v[t][:7])
                if i<=5:assert not p
                else:
                    B=[[g.get((j,),Z)for j in range(6)]for g in sig]
                    assert rank(B+[ [p.get((j,),Z)for j in range(6)] ])==3
            if i<=7:
                assert all(y==z for x,y,z in zip(b,v[t],exact)if x)
                if i==7:
                    helper.append([v[t][j]-exact[j]for j in (7,8)])
            assert dot(b,v[t])==f/i
    assert rank(helper)==2
    step=[dot(row,[x**6 for x in c])for row in A]
    def9=63*dot(b,[x*z for x,z in zip(c,step)])-O
    assert def9
    print("Twenty literal physical rows; two true zero-mass forward helpers.")
    print("Three-mode restore pivot live; size-seven helper discrepancy rank two.")
    print("Thirteen live scalar sites exact on P13; raw D0 and true b^T A=b^T(1-c).")
    print("All 200 original rooted tests through order eight; strict mixed order-nine failure.")
    print("The repaired active rows are pure on all through-size-seven stage profiles.")
    return A,b,c


if __name__=="__main__":
    build()
