"""Independent rational amplitudes and exact dependencies of the late proof."""
from pathlib import Path
import runpy
import sys

base=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(base/'erk12-beta-virtual-five-first-dead'))
from head import Q,fe,fe4,fe5,data,z,tree,H,TT,ae,size
from build import low_checks

low_checks()
A=[[]]+fe
c=[sum(row)for row in A]
assert sum((b-l)*x**4 for b,l,x in zip(fe5,fe4,c,strict=True))==Q(1,2080)
A,_,B,L,e,x,y=data()
bush=((),(),(),())
F=tree(A,TT,H)
actual=[5*ae(A[j],F,bush,H)-e**5 for j in range(6,10)]
assert actual==[e**5/208*u for u in (-H(1,2),-1,H(1,2),1)]
print('Independent exact actual e-family grade-six slope e^5/208.')
old=runpy.run_path(str(base/'erk12-beta-first-dead-closure'/'check.py'))
J,T,mul,sc,add,ell=(old[k]for k in ('J','T','mul','sc','add','ell'))
assert all(not ell([0]*(i+1)+J)for i in range(5))
assert add(mul(T(0),T(2)),sc(mul(T(1),T(1)),-1))==sc(mul(mul([1,-1],[1,-1]),mul([1,-1],[1,-1])),old['Q'](1,72))
print('Exact late contact variance (1-s)^4/72 with no sign fit.')
