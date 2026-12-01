"""Independent raw order-twelve failure of the frozen literal tableau."""
import ast
from pathlib import Path
from hashlib import sha256
from fractions import Fraction as F
import sys
ROOT=Path(__file__).resolve().parent.parent
SOURCE=ROOT/'erk12-twenty-moving-one-endpoint-jacobi-ingress'/'physical.py'
assert sha256(SOURCE.read_bytes()).hexdigest()=='db3e46fe9590c8eeedf9751dc474bbc39fb51932bcda1c508790365c34582935'
sys.path.insert(0,str(SOURCE.parent))
tree=ast.parse(SOURCE.read_text())
run=next(t for t in tree.body if isinstance(t,ast.FunctionDef) and t.name=='run')
# Export its literal projected tableau and exactly combine the output aliases.
# No source-path or late determinant formulas enter this evaluation.
run.body+=ast.parse(
    "raw_b=[I(0)]*8+list(reversed(weight))\n"
    "b=[raw_b[i]+sum((raw_b[j]for j,k in aliases.items()if k==i),I(0))for i in keep]\n"
    "return O,b,[clocks[i]for i in keep]"
).body
ctx={'__name__':'literal_source','__file__':str(SOURCE)}
exec(compile(ast.fix_missing_locations(tree),str(SOURCE),'exec'),ctx)
A,b,c=ctx['run']()
assert len(A)==len(b)==len(c)==20
mv=ctx['mv']
# Five leaves and the size-six bush as children of the root.
q=[x**5 for x in c]
phi=[x*mv(row,q)for x,row in zip(q,A,strict=True)]
e=mv(b,phi)-F(1,72)
assert F(24,10**7)<e.l<=e.u<F(26,10**7)
print('true size-12 residual bPhi−1/72 enclosed:',e)
print('PASS: nonzero original order-twelve condition on the frozen literal anchor')
