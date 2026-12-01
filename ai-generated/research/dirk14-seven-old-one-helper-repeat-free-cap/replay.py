"""Exact old rank, chronological endpoint coefficients and degree budgets."""
import importlib.util
from pathlib import Path
from fractions import Fraction
import sympy as s

def old_rank():
    p=Path(__file__).resolve().parent.parent/"dirk14-seven-old-two-proper-repeats-p4"/"replay.py"
    spec=importlib.util.spec_from_file_location("literal_old",p)
    o=importlib.util.module_from_spec(spec);spec.loader.exec_module(o)
    K,Z,O,C=o.K,o.Z,o.O,o.X
    c,_,A,D=o.named()
    h=o.q(1,5)
    B=C*(C-1)
    S=[B*(C**j-o.q(6,(j+2)*(j+3)))for j in range(1,4)]
    vc=lambda p:[p.get((j,),Z)for j in range(7)]
    sig=list(map(vc,S))
    assert o.rank(sig)==3 and all(not o.J(p,O)for p in S)
    t,sz=o.trees(7)
    v={():[O]*7};u={():O};p={():Fraction(1)}
    co=[]
    for n in range(1,8):
        for a in t[n]:
            if a:
                r=[O]*7;b=O;k=Fraction(1)
                for w in a:
                    r=[z*o.dot(row,v[w])for z,row in zip(r,A)]
                    b*=o.J(D(v[w]),h)
                    k*=p[w]/sz[w]
                v[a],u[a],p[a]=r,b,k
            pure=C**(n-1)*K.convert(p[a])
            dif=pure-D(v[a])
            if n<=5:assert not dif
            if n<=6:assert u[a]==o.val(pure,h) and o.rank([*sig,vc(dif)])==3
            assert v[a][0]==o.val(pure,Z) and v[a][-1]==o.val(pure,O)
            e,f=divmod(dif,B)
            assert not f and e.degree()<=n-3
            co.append([e.get((j,),Z)for j in range(5)]+[u[a]-o.val(pure,h)])
    assert len(co)==85 and o.rank(co)==6
    print("85 actual low inputs over Q(sqrt(15)): degree-four decoder, three restores, one-helper coefficient rank six.")

def tests():
    T,y=s.symbols("T y")
    p=T*(T-y)
    k=(T-y)*(T-1)
    I=lambda f:s.integrate(f,(T,0,y))
    z=lambda f:s.expand(f)==0
    assert z(I(p)+y**3/6) and z(I(k)-y**2*(3-y)/6)
    assert s.cancel(I(p/(1-y))+y**3/(6*(1-y)))==0
    # Last-column D2-D1 at a suffix formed only of physical endpoint clocks.
    for X in (s.Integer(0),s.Integer(1)):
        assert X**2-X==0 and X**2/2-X**3/3==X/6
        assert X**2/12==X/12
    for n in range(6,13):
        e=12-n
        for m in (13,12,11):
            if n>m-2:
                assert n>=10 and n-2+e==10<m
                dr=n-m+1;dp=m-8
                assert dp>=0 and dp+dr==n-7
                assert 7+dp+dr<n+1 and 6+dp+dr<n
                assert n-2>=7 and n-2>dp+dr
        if n in (9,10):
            assert n-2+(2 if n==9 else 1)<10
            assert 2+(n-9)+7<n+1 and 2+(n-9)+6<n
    print("Exact last-proper endpoint taps and nonzero degree-two primitives; all live-count and marked Lagrange budgets.")

if __name__=="__main__":
    old_rank()
    tests()
