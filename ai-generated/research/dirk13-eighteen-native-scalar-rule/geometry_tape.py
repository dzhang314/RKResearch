"""Exact outward extension of the checked root arithmetic, no new variables."""
from pathlib import Path
from fractions import Fraction
import sys, importlib.util
sys.path.insert(0,str(Path(__file__).resolve().parent.parent / "dirk13-eighteen-native-rational-root"))
import lattice_program as l
from lattice_program import ROOT, y, weight, s, ops2, consts, literal, ev, sp
old_count=len(ops2)
assert old_count==583
xs=[s*yi for yi in y]
mterms=[[wi*xi**j for wi,xi in zip(weight,xs)] for j in range(5)]
mom=[sum(z,literal(0)) for z in mterms]
beta=lambda j: sp.Rational(1,(j+2)*(j+3))
M=sp.Matrix(5,5,lambda i,j:beta(i+j))
Mi=M.inv()
assert M*Mi==sp.eye(5)
coterms=[[literal(Mi[i,j])*m for j,m in enumerate(mom)] for i in range(5)]
co=[sum(z,literal(0)) for z in coterms]
N=sp.Symbol('N')
J7=sp.Poly(sp.jacobi(7,1,1,2*N-1),N)
cs=[J7.nth(k) for k in range(8)]
v7=[wi*ev(cs,xi) for wi,xi in zip(weight,xs)]
v7sum=sum(v7,literal(0))
defect=14*v7sum/(co[-1]*literal(J7.LC()))
brackets=[('19/100','21/100'),('45/100','49/100'),
          ('70/100','75/100'),('90/100','94/100')]
fences=[ev(co,literal(q)) for pair in brackets for q in pair]
spec=importlib.util.spec_from_file_location('trace_numeric',
        ROOT.parent/'erk11-seventeen-kernel-root-audit'/'trace_numeric.py')
trace=importlib.util.module_from_spec(spec)
sys.modules['make_program']=l
spec.loader.exec_module(trace)
tape,_,_=trace.trace(192,90)
b=lambda q:tape[q.i][1]
bounds=lambda q:(b(q).l,b(q).h)
ss=lambda q:1 if b(q).l>0 else -1 if b(q).h<0 else 0
assert ss(co[-1])==1 and ss(defect)==-1
assert [ss(p) for p in fences]==[1,-1,-1,1,1,-1,-1,1]
for i,x in enumerate(xs):
    assert b(x).lo>0 or b(x).hi<0
    assert 100*b(x).hi<19*(1<<192)
    for xx in xs[:i]:
        assert b(x).hi<b(xx).lo or b(xx).hi<b(x).lo
if __name__=='__main__':
    print('new checked range registers:',len(ops2)-old_count)
    print('quartic fences:',[(wi.i,ss(wi)) for wi in fences])
    print('prescribed X registers:',[x.i for x in xs])
    print('coeff and defect:', [c.i for c in co],defect.i)
