"""Replay the certified second-f case over the pinned honest-e inlet."""
from pathlib import Path
from hashlib import sha256
import runpy

src = Path(__file__).resolve().parents[1] / "erk12-child4-honest-e-width10" / "verify.py"
assert sha256(src.read_bytes()).hexdigest() == "65a51b111cd246aeeb626e30450147e857ed662de1c30bcd0bd2a0d4ffd6f393"
w = runpy.run_path(str(src))
P, r4n, r5n, A10, add, f, Z, grow_layers = (w[key] for key in ("P","r4n","r5n","A10","add","f","Z","grow_layers"))
# A real second contact at f, not a nominal repeat of g:
# the disagreement (I-C)r4-5r5 has support only on the first pair.
x=f;xj=7;CA=P.clocks(A10)
assert CA[xj]==x and CA.count(x)==1
DD=[(1-c)*u-5*v for c,u,v in zip(CA,r4n,r5n,strict=True)]
assert all(v==0 for i,v in enumerate(DD)if i not in (8,9))
assert DD[8]+DD[9]==0 and DD[8]!=0
q4=[u+v/(c-x)if i!=xj else u/2 for i,(c,u,v)in enumerate(zip(CA,r4n,DD,strict=True))]
q4+=[r4n[xj]/2]
assert q4[-1]!=0 and sum(q4,Z)==P.beta(0,4)
A11=add(A10,q4,r5n)
assert P.clocks(A11)[-1]==x
assert P.check(A11,q4,4,7)==P.unscaled(A11,q4,4,7)==85
F11,U11=P.engine(A11)
assert all(U11(t)[-1]==x**n for n,S0 in enumerate(P.layers[:4],1)for t in S0)
assert any(U11(t)[-1]!=U11(t)[xj]for t in P.layers[4])
q3=[4*v/(1-y)for v,y in zip(q4,P.clocks(A11),strict=True)]
q3+=[P.beta(0,3)-sum(q3,Z)]
assert q3[-1]!=0
A12=add(A11,q3,q4)
grow_layers(8)
assert P.clocks(A12)[-1]==1
assert P.check(A12,q3,3,8)==P.unscaled(A12,q3,3,8)==200
WE=[i for i,v in enumerate(q3)if v!=0]
FF,UU=P.engine(A12)
assert all(UU(t)[i]==P.clocks(A12)[i]**n for n,S0 in enumerate(P.layers[:4],1)for t in S0 for i in WE)
assert q3[5]==0 and any(q3[i]!=0 and A12[i][5]!=0 for i in range(6,12))
print('true second f contact gives beta4/7 width11, beta3/8 width12; all live output sites truly through child4')
print('unit mass',q3[-1].encl().str(12),'carrier index 6 is still silent for q3 but causally used')
print('no ordinary bound asserted')
