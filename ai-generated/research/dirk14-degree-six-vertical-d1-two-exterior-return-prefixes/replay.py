"""Two exact literal four-row blocks, without a scalar attachment claim."""
from pathlib import Path
from runpy import run_path
from sympy import QQ, Rational, sqrt

base=Path(__file__).resolve().parent.parent
old=run_path(str(base/"dirk14-degree-six-vertical-d1-two-exterior-return-cap"/"replay.py"))
s=64297
assert 253**2<s<254**2
K=QQ.algebraic_field(sqrt(s))
O,I=K.zero,K.one
put=K.from_sympy
ro=Rational(-101,46)
r=put(ro)
y=put(Rational(-23,100))


def solve(A,b):
    a=[row[:]+[v] for row,v in zip(A,b)]
    n=len(a)
    for k in range(n):
        i=next(i for i in range(k,n) if a[i][k]!=O)
        a[k],a[i]=a[i],a[k]
        v=a[k][k]
        a[k]=[q/v for q in a[k]]
        for j in range(n):
            if j!=k:
                v=a[j][k]
                a[j]=[u-v*w for u,w in zip(a[j],a[k])]
    return [row[-1] for row in a]


def dot(p,q):
    return sum((a*b for a,b in zip(p,q)),O)


def check(sign):
    zo=(Rational(24139,7176)+sign*Rational(101,7176)*sqrt(s))
    z=put(zo)
    def m(k):
        return put(old[k].subs({old["r"]:ro,old["z"]:zo}))
    assert m("A")==O and m("K")!=O
    nu=-m("J0")/m("K")
    assert nu!=O and nu!=2*I/3
    assert m("hz")!=O
    g=[I/2,O,O,-I/2]
    h=[2*I/3,m("hr"),m("hz"),2*nu-2*I/3]
    assert all(v!=O for v in h) and h[0]!=h[3]
    X=[I,r,z,I]
    A=[[I,O,O,O],[m("d"),r-m("d"),O,O],[m("s1"),m("s2"),m("s3"),O]]
    dg=dot(A[1],g)/h[1]
    cg=I-dg*h[0]/g[0]
    row=solve([[I]*4,X,[v*v for v in X],g],
              [I,I/2+g[3],I/3+h[3],cg*g[3]+dg*h[3]])
    assert row[1]!=O and row[2]!=O and row!=A[0]
    A.append(row)
    # Physical y scale, tracking true stage, first-defect and second-defect units.
    X=[y*v for v in X]
    A=[[y*v for v in row] for row in A]
    g=[y*y*v for v in g]
    h=[y**3*v for v in h]
    phi=[[u,v,v*x,v*x*x] for u,v,x in zip(g,h,X)]
    def Aread(v):
        return [dot(a,v) for a in A]
    for j in range(6):
        v=[a-x**(j+1)/(j+1) for a,x in zip(Aread([x**j for x in X]),X)]
        if j<=2:
            assert v==([O]*4,g,h)[j]
        else:
            n=min(j,4)
            pr=[p[:n] for p in phi]
            co=solve(pr[:n],v[:n])
            assert [dot(p,co) for p in pr]==v
    assert Aread(g)==[y*cg*u+dg*v for u,v in zip(g,h)]
    for j in range(3):
        v=Aread([u*x**j for u,x in zip(h,X)])
        n=min(j+3,4)
        pr=[p[:n] for p in phi]
        co=solve(pr[:n],v[:n])
        assert [dot(p,co) for p in pr]==v
    assert g[0]+g[3]==O and h[0]!=h[3] and X[0]==X[3]
    assert all(X[i]!=X[j] for i in range(3) for j in range(i))
    print(f"Exact embedding {sign:+d}: both original exterior taps live on the returning copy; all forty actual low reads verified.")


for sign in (-1,1):
    check(sign)
