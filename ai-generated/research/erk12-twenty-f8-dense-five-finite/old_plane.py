"""Verify that the old S-plane bank exists over a three-variable rational function field."""
import ast
from functools import reduce
from pathlib import Path
from hashlib import sha256
from sympy import QQ, Poly, factor, factor_list, cancel
from sympy.polys.fields import field
L,a,b,r=field("a b r",QQ)
K=lambda x:L(int(x) if isinstance(x,bool) else x)
Z,O=L(0),L(1)
R=Path(__file__).resolve().parent.parent / "erk12-twenty-one-real" / "build21.py"
assert sha256(R.read_bytes()).hexdigest()=="2eb3699ea6712e2598054564db7e6994ea4d4c4b9d00030cb961be88a83e2b79"
t=ast.parse(R.read_text())
W={'vec0','pad','e','add','mul','nd','ev','I','ell','s','sol','solve','powrow','coords','cardinal','reverse','dt'}
cells=[u for u in t.body if isinstance(u,ast.FunctionDef) and u.name in W]
exec(compile(ast.Module(body=cells,type_ignores=[]),str(R),'exec'),globals(),globals())
powrow=lambda c,n:[O]+[c**i for i in range(1,n)]
print("starting exact three-variable old S-plane solver",flush=True)
A,D=reverse(a,b,r)
print("literal true node field and every old word checked")
from sympy import Matrix
from itertools import chain
C=coords(A)
dd=[dt(row,C)-yy**2/2 for row,yy in zip(A,C)]
M=[powrow(ci,4)+[di,ci*di]for di,ci in zip(dd,C)]
aa,bb,rr=(x.as_expr() for x in (a,b,r))
MDet=factor(Matrix([[x.as_expr() for x in row]for row in M]).det(method="domain-ge"))
D4=6*aa*bb-4*aa-4*bb+3
Dr=2*aa*bb*rr-aa*bb-aa*rr-bb*rr+rr
expected=-aa**3*bb*rr*(rr-aa)*(aa-1)*(aa-bb)*(rr-bb)*(bb-1)*(2*bb-1)*(rr-1)/(4*(2*aa-1)*D4*Dr)
assert cancel(MDet-expected)==0
guard=Poly(aa*bb*rr*(aa-1)*(bb-1)*(rr-1)*(aa-bb)*(aa-rr)*(bb-rr)*(2*aa-1)*(2*bb-1)*D4*Dr,aa,bb,rr,domain=QQ)
for x in chain.from_iterable(A+D):
    for q,e in factor_list(Poly(x.denom.as_expr(),aa,bb,rr,domain=QQ))[1]:
        assert guard.rem(q).is_zero
print("literal decoder determinant",MDet)
print("all actual old specialization denominators checked")
