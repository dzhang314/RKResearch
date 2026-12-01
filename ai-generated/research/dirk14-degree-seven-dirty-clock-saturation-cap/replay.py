"""Exact dirty-coordinate saturation and the inherited real rank-two minor dispatcher."""
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
from runpy import run_path

from sympy import Matrix, Poly

root=Path(__file__).resolve().parent.parent
with redirect_stdout(StringIO()):
    ex=run_path(str(root/"dirk14-degree-seven-five-copy-dirty-old-bank/replay.py"))
    gen=run_path(str(root/"dirk14-moving-old-jacobi-ten/generic.py"))
A,C,D,H,F7,quiet,col=(ex[k]for k in ("A","C","D","H","F7","quiet","col"))
F=Matrix.hstack(*F7)
F1=F.row_join(Matrix.diag(*C)*F)
assert F.rank()==5 and F1.rank()==6
assert all(x==0 for row in quiet for x in F1[row,:])
assert (D*F).rank()==2 and (D*F1).rank()==3
raw=F.row_join(A*F).row_join(A*col(lambda c:c**6)-col(lambda c:c**7/7))
assert raw.rank()==8 and raw[quiet,:].rank()==3
print("Exact literal fixture: the true one-leaf step grows the old five-dimensional deviation plane to all six dirty coordinate directions.")

A,c,h,g,dd=(gen[k]for k in ("A","c","h","r","dot"))
d1=[t**3*a for t,a in zip(c,h)]
d2=[a*a for a in h]
ss=[t**6 for t in c]
rows=[[dd(A[i],d1),dd(A[i],d2),dd(A[i],ss)-c[i]**7/7] for i in (5,7)]
p=[]
for i,j in ((0,1),(0,2),(1,2)):
    v=rows[0][i]*rows[1][j]-rows[0][j]*rows[1][i]
    assert v
    p.append(Poly(v.numer.as_expr(),g.as_expr()))
r=g.as_expr()
assert p[0].gcd(p[1]).gcd(p[2]).monic().as_expr()==Poly(r**3*(r-1)**3,r).as_expr()
print("All three actual inherited high-read minor numerators have gcd r^3(r−1)^3; no separated regular inherited rank drop.")
