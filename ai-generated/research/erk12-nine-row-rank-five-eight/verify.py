"""Exact grade-six profile ranks and two genuine strict-extension witnesses."""
from contextlib import redirect_stdout
from functools import lru_cache
from hashlib import sha256
from io import StringIO
from pathlib import Path
from runpy import run_path
import sys
import sympy as s

if not __debug__:
    raise RuntimeError("Assertions are required")
if len(sys.argv)!=2:
    raise SystemExit("usage: python3 verify.py /path/to/first-departure/verify.py")
source=Path(sys.argv[1])
assert sha256(source.read_bytes()).hexdigest()==(
    "092571250ab742fd49d158cebaffd89e69beb6fc1dfaff92190da9b8a1801e4f"
)
with redirect_stdout(StringIO()):
    p=run_path(str(source))
q=s.Rational
head=p["head"]
xSym,dSym,eSym,zSym,wSym=(p[k] for k in ("x","D","E","Z","W"))
ts0=-q(3,4)*(xSym-1)*(2*xSym-1)**2*(xSym**3-xSym**2-6*eSym)
C0=-30+505*xSym/3-1220*xSym**2/3+815*xSym**3/3
p0=p["ta"](5)
q0=eSym**2-2*dSym-C0*eSym-54*zSym
P=p["P"]
assert s.expand(ts0-p["TS"])==0
assert s.expand(q0.subs(zSym,xSym*eSym/2-dSym/27)-eSym*(eSym-P))==0
assert s.expand(q0.subs({xSym:1,dSym:0})-(eSym**2-q(10,3)*eSym-54*zSym))==0
assert s.expand((xSym**2*(xSym-1)/6-P)*6+
                (3*xSym-1)*(3*xSym-2)*(181*xSym-90))==0

def subs(expr,A):
    return s.Matrix([expr.subs(env) for env in p["eval_list"](A)])

def stage_matrix(A):
    one,x,X,d,e,z,w=p["stage_data"](A)
    return s.Matrix.hstack(one,x,X*x,X**2*x,X**3*x,d,e,X*e,z)

headinv=stage_matrix(head).inv()

def append(A,entries,taps):
    assert len(taps)==A.rows-9
    env=dict(zip((xSym,dSym,eSym,zSym),map(q,entries)))
    target=s.Matrix([[t.subs(env) for t in p["targets"]]])
    if taps:
        target-=s.Matrix([taps])*stage_matrix(A)[9:,:]
    row=(target*headinv).row_join(s.Matrix(1,len(taps),taps))
    new=A.row_join(s.zeros(A.rows,1)).col_join(row.row_join(s.zeros(1,1)))
    check=p["eval_list"](new)[-1]
    assert all(check[k]==v for k,v in env.items())
    return new,row

def audit(A,expected=(5,8)):
    one,x,X,d,e,z,w=p["stage_data"](A)
    T=A
    r=T*X**4*x-subs(p0,A)
    D=subs(q0,A)
    h,v=(subs(p[k],A) for k in ("H","V"))
    assert r[:9,:]==D[:9,:]==s.zeros(9,1)
    assert A*(h-18*v)==subs(ts0,A)-18*r
    assert (X-s.eye(A.rows))*(z-X*e/2)==2*d/81
    @lru_cache(None)
    def phi(t):
        result=one
        for child in t:
            result=result.multiply_elementwise(T*phi(child))
        return result
    def pure(t):
        n=p["size"](t)
        return phi(t)-q(n,p["factorial"](t))*X**(n-1)*one
    dirs=p["chosen"](A)
    bases=(s.Matrix.hstack(*dirs[:5]),s.Matrix.hstack(*dirs,r,D))
    for j,f,S in zip((5,6),expected,bases):
        F=s.Matrix.hstack(*(pure(t) for t in p["trees"] if p["size"](t)<=j+1))
        assert F.row_join(S).rank()==F.rank()==S.rank()==f
    return r,D,h,v

audit(head,(5,7))

# Projective branch R=0: nonzero spill at a contact, invisible to both inputs,
# then a physical departure at a different clock with literal nonzero tap.
A10,a10=append(head,(q(1,2),0,1,q(1,4)),[])
r,D,h,v=audit(A10)
assert r==s.zeros(10,1) and D[9]==q(25,24) and h[9]==v[9]==0
A11,a11=append(A10,(q(1,4),0,-q(1,128),-q(1,1024)),[1])
r,D,h,v=audit(A11)
assert r==s.zeros(11,1) and D[9]==q(25,24) and v[10]!=0 and A11[10,9]==1
print("R=0 witness: spill at stage 10, first h,v departure at 11, T_11,10=1")
print("stage 10:", " ".join(map(str,a10)))
print("stage 11:", " ".join(map(str,a11)))
print("quadratic residuals at stages 10,11:",D[9],D[10])

# Finite-projective case with slope zero: spill and departure coincide, and
# the second independent pair can appear immediately with a literal tap.
B10,b10=append(head,(q(1,4),0,0,0),[])
r,D,h,v=audit(B10)
assert D==s.zeros(10,1) and r[9]!=0 and v[9]!=0
B11,b11=append(B10,(q(2,5),0,0,0),[1])
r,D,h,v=audit(B11)
assert D==s.zeros(11,1) and r[9]!=0 and v[10]!=0 and B11[10,9]==1
assert s.Matrix([[h[9],v[9]],[h[10],v[10]]]).det()!=0
print("D=0 witness: spill and departure at stage 10, independent second pair at 11")
print("stage 10:", " ".join(map(str,b10)))
print("stage 11:", " ".join(map(str,b11)))
print("primitive residuals at stages 10,11:",r[9],r[10])
print("All 85 rooted weight vectors through size seven checked for both witnesses")
