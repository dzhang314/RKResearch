"""Exact early quiet determinant and guarded invariance of a final dirty change."""
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
from runpy import run_path

from sympy import Matrix, Poly, Rational as Q, cancel, diff, symbols

root=Path(__file__).resolve().parent.parent
with redirect_stdout(StringIO()):
    old=run_path(str(root/"dirk14-degree-seven-five-copy-dirty-old-bank/replay.py"))
# The original ninth quiet candidate: genuinely solve the nine low input reads.
Vn,ix,raw,cn,hn,r=map(old.get,("Vn","ix","raw","cn","hn","r"))
x=symbols("x")
M=Vn[:8,:][:,ix]
p0=M.nullspace()
assert len(p0)==1
p0=sum(p0[0][i]*x**i for i in range(6))
Qpol=300*x*x-234*x+17
assert Poly(p0+x*(x-1)*(100*x-17)*Qpol/149088,x).is_zero
J=lambda p:sum(v*x**(k[0]+1)/(k[0]+1) for k,v in Poly(p,x).terms())
assert Poly(J(p0),x).gcd(Poly(Qpol,x)).degree()==0

ct,ht=cn[:8],hn[:8]
v1=Matrix([c**3*h for c,h in zip(ct,ht)])
v2=Matrix([h*h for h in ht])
v3=Matrix([c**6 for c in ct])
A8=Matrix(raw[:8])[:,:8]
f=[]
for v,w in zip((v1,v2,v3),(0,0,x**6)):
    q,free=M.gauss_jordan_solve(v)
    q=q.subs({t:0 for t in free})
    p=sum(q[i]*x**i for i in range(6))
    f.append(cancel(J(p)+(w-p)*J(p0)/p0))
f[2]-=x**7/7
at1=[(A8*v)[5] for v in (v1,v2,v3)]
atr=[(A8*v)[7] for v in (v1,v2,v3)]
at1[2]-=Q(1,7)
atr[2]-=r**7/7
d=cancel(Matrix([at1,atr,f]).det())
want=55152818062123*x**3*(x-1)**3*(100*x-17)**3/(2703282978816000000000000000*Qpol)
assert cancel(d-want)==0
print("Exact earliest quiet determinant at r=17/100: only the three old collision clocks are zeros; both low-feature poles fail the undivided primitive test.")

A,F,D,C,H,X,E,U,pol,col=map(old.get,("A","F","D","C","H","X","E","U","pol","col"))
top=lambda f:Poly(f,X).nth(7)
K6=pol(A*col(lambda c:c**6))-(1-X)**7/7
K7=pol(A*col(lambda c:c**7))-(1-X)**8/8
e_y=Matrix([int(i==9) for i in range(11)])
V=pol(e_y)
dens=[-diff(e,X) for e in E]+[e+top(e)*diff(K7,X) for e in E]+[-diff(K6,X)]
vec=lambda e:[Poly(e,X).nth(i) for i in range(7)]
rank=lambda arr:Matrix(list(map(vec,arr))).rank()
assert rank(dens)==5
assert rank(dens+[diff(U,X),diff(V,X)])==7
F7=Matrix.hstack(*old["F7"])
rv=A*col(lambda c:c**6)-col(lambda c:c**7/7)
RS=Matrix.hstack(F7,rv,A*F7)
assert F7.rank()==5 and RS.rank()==8
assert rank(dens)==RS.rank()-3

# Change only the actual last dirty feature row at the same numerical clock.
# All decoded changes are scalar multiples of its pure last-coordinate polynomial U.
hi=symbols("hi")
inv=F.inv()
candidate=Matrix([old["feat"](C[-1],hi)])
den=(candidate*inv[:,10])[0]
assert den == -Q(37,6368063593)*(3807608875*hi-224798901)
rawv=[Matrix([H[i]*C[i]**3 for i in range(10)]+[0]),
      Matrix([H[i]**2 for i in range(10)]+[0])]
base=list(map(pol,rawv))
fixture=[-diff(e,X) for e in base]+[e+top(e)*diff(K7,X) for e in base]+[-diff(K6,X),diff(U,X),diff(V,X)]
rep=U+top(U)*diff(K7,X)
det=lambda arr:Matrix(list(map(vec,arr))).det()
assert det(fixture)!=0
assert all(det(fixture[:i]+[rep]+fixture[i+1:])==0 for i in (2,3))
assert rank([diff(v,X) for v in E+[K6,U]]+[rep])==rank([diff(v,X) for v in E+[K6,U]])
print("Exact intrinsic density rank five already on the displayed literal prefix; the augmented fixed-geometry rank is seven.")
print("Both moving-detector coefficients vanish exactly; the cleared last-height equation's only root is the excluded feature pole.")
