"""The saved-family low continuation gate forces collision with the raw clock."""
from pathlib import Path
from os import environ
from hashlib import sha256
import importlib.util,sys
sys.dont_write_bytecode=True
research=Path(environ.get('RK_RESEARCH_DIR',str(Path(__file__).resolve().parents[1])))
src=research/'erk12-child4-raw-e-width9-inlet'/'verify.py'
assert sha256(src.read_bytes()).hexdigest()=='1c1469f1aa4b41ba4e08ef32069a15d858e9ffdbeb60c64c2ff5b54c232b95f2'
sp=importlib.util.spec_from_file_location('saved_early_inlet',src)
W=importlib.util.module_from_spec(sp)
sp.loader.exec_module(W)
P,Q,QM,Algebra=W.P,W.Q,W.QM,W.Algebra
Z,O=W.Z,W.O
A11,q3,q4,qq5,I=W.A11,W.q3,W.q4,W.qq5,W.I
linsols,add,grow_layers=W.linsols,W.add,W.grow_layers

from flint import fmpq_mat
ell=P.fun
D0=W.Dmon
R5=P.nodes(W.C)
assert ell(R5,4)==ell(R5,5)==0
assert 32*ell(D0,3)==ell(D0,2)
assert all(ell(D0,j)==0 for j in (4,5,6))
assert 840*ell(D0,7)+Q(7,99)*ell(D0,3)==0
gamma=32*ell(R5,3)-ell(R5,2)-Q(360*99,7)*ell(R5,6)
assert gamma!=0 and not gamma.encl().contains(0)
assert P.val(R5,W.e)!=0 and P.val(D0,W.e)==0
T,U=P.engine(A11)
C=P.clocks(A11)
D2=[v-c*c for v,c in zip(U(((),)),C,strict=True)]
D3=[v-c**3 for v,c in zip(U((((),),)),C,strict=True)]
assert D2[1]==-C[1]**2 and D2[1]!=0
assert all(x==0 for i,x in enumerate(D2)if i!=1)
assert D3[2]==-W.h**3 and D3[2]!=0
assert D3[3]==4*W.h**3 and D3[4]==-8*W.h**3
assert all(x==0 for x in D3[5:])
assert C[2]==W.h and C[3]==C[4]==2*W.h
P.A=Q
L=lambda j,k:P.beta(j,k)
g=[32*L(i,3)-L(i,2)-Q(360*99,7)*L(i,6)for i in range(6)]
h=[Q(i==0)for i in range(6)]
assert all(g[i]==Q(13,1470)*h[i]-Q(i==5,97020)+Q(i==1,2352)+Q(2484,7)*L(i,4)-Q(14760,7)*L(i,5)+Q(20,7)*L(i,3)for i in range(6))
M=fmpq_mat([h,[L(i,4)for i in range(6)],[L(i,5)for i in range(6)],g])
d=[Q(0),Q(-4,165),Q(18,55),Q(-12,11),Q(1),Q(0)]
D=fmpq_mat([[a,b]for a,b in zip(d,[Q(0)]+d[:-1],strict=True)])
assert D.rank()==2 and M.rank()==4 and M*D==fmpq_mat([[Q(0),Q(0)]]*4)
print('saved-family forced scalar moment function, fixed e-distinct certificate',gamma.encl().str(14))
print('exact polynomial kernel is span(d0, X d0); vanishing forces a true clock to coincide with raw e')
