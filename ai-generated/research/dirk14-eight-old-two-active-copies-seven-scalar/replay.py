"""Exact two-mark fourth off row in the double active overlap."""
from importlib.util import spec_from_file_location,module_from_spec
from pathlib import Path
import sys
from sympy import QQ,Poly,Rational,symbols
from sympy.polys.fields import field

HERE=Path(__file__).resolve().parent
PRE=HERE.parent/"dirk14-eight-old-two-active-copies-six-scalar"
sys.path.insert(0,str(PRE))
sp=spec_from_file_location("two_overlap_scalar",PRE/'replay.py')
base=module_from_spec(sp);sp.loader.exec_module(base)
C=[-16,-179,152,168]

def site(z,one):
    return (9968*one/49493)*z*z+(67712*one/148479)*z+16820*one/148479

def exact():
    K,z,w=field('z,w',QQ);Z,O=K.zero,K.one
    F=base.Frame(Z,O)
    X,rows,S,pivs,eqs=F.four(2*O/3,2*O/5,z,w)
    zs,ws=z.as_expr(),w.as_expr()
    cp=Poly(sum(a*zs**j for j,a in enumerate(C)),zs,domain=QQ)
    assert cp.is_irreducible and cp.count_roots(Rational(73,100),Rational(74,100))==1
    eta=site(z,O).as_expr()
    def van(a):
        v=a.subs(ws,eta).as_numer_denom()[0]
        assert Poly(v,zs,domain=QQ).rem(cp).is_zero
    van(eqs[0].numer.as_expr())
    for a in eqs[1:]:
        p=a.numer.as_expr()
        van(p)
        van(p.diff(ws))
    print("The exact cubic third row and both literal fourth marked numerators share the proved separated root (square check).")

def build():
    A,Q,Z,O=base.A,base.Q,base.Z,base.O
    z=base.bisect(base.QP(C),Q(73,100),Q(74,100),420)
    x=A(Q(2,3));y=A(Q(2,5));w=site(z,O)
    F=base.Frame(Z,O)
    X,rows,S,pivs,es=F.four(x,y,z,w)
    for j,u in enumerate(X):
        for v in X[:j]:base.nz(u-v)
    for u in pivs+S[3:]:base.nz(u)
    assert w>A(Q(55,100)) and w<A(Q(56,100))
    H=[Z,F.ha,F.hb]+[Z]*4
    for i,r in enumerate(rows):
        assert (F.dot(r,H)-S[i]).contains(0)
        assert (F.dot(r,[a*b for a,b in zip(X,H)])-X[i]*S[i]).contains(0)
        for j in range(3):
            tgt=H[i]if j==2 else Z
            assert (F.defj(r,X[:i+1],j)-tgt).contains(0)
    for u in es:assert u.contains(0)
    print("Seven genuine reverse rows; all low row pivots, shared and off heights, and gaps strictly live.")
    return (F,X,rows,H,S,pivs)

if __name__=='__main__':
    exact()
    base.scalar(build())
