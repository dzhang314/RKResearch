"""Exact scalar and original mark guards for the dual-honest-contact tail veto."""
from pathlib import Path
from os import environ
from hashlib import sha256
import importlib.util
repo=Path(environ.get('RK_RESEARCH_DIR',Path(__file__).resolve().parent.parent))
old=repo/'erk12-honest-two-contact-grade-seven'
mf=(old/'MANIFEST.sha256').read_bytes()
assert sha256(mf).hexdigest()=='c9484dcf85d9e0a6db12ada4112fa7c38f61da1706fcecefba480a6dbbedaece'
for line in mf.decode().splitlines():
    h,name=line.split()
    assert sha256((old/name).read_bytes()).hexdigest()==h
sp=importlib.util.spec_from_file_location('two_contact_exact_source',old/'verify.py')
M=importlib.util.module_from_spec(sp);sp.loader.exec_module(M)
Q,P,Z,O=M.Q,M.P,M.Z,M.O
A14,r3,p4,q5,c,H0,S,I=M.dual(Q(1,7),Q(1,3),Q(-2,7),Q(1,5),Q(-1,8),Q(83,100))
x,y=S[-2:]
N=P.nodes(S[:5]);B=P.nodes(S[:6]);R=P.nodes(S)
P3,P4,P5,P6=[P.fun(N,j)for j in (3,4,5,6)]
a3,a4,a5=[P.fun(B,j)for j in (3,4,5)]
d3,d4=[P.fun(R,j)for j in (3,4)]
assert a5!=0 and d3!=0 and d4!=0
assert x!=y
assert a3*P6==a5*P4 and a4*P6==a5*P5
assert d3/d4!=a4/a5
assert (1-x)*(P4*P6-P5*P5)==-P5*P6
assert d3*a5-d4*a4==((1-y)*(P4*P6-P5*P5)+P5*P6)*a5*a5/(P6*P6)
print('terminal scalar ratio incompatible with a first13 fourth-minus-fifth Beta read')

# Old true low and rough masks used to strip potential output weights.
F,U=P.engine(A14)
D2=[v-z**2 for v,z in zip(U(((),)),c,strict=True)]
D3=[v-z**3 for v,z in zip(U((((),),)),c,strict=True)]
assert all((d!=0)==(i==1)for i,d in enumerate(D2))
raw=(1,2,3,4,5)
assert all((d!=0)==(i in raw)for i,d in enumerate(D3))
assert c[1]==c[5] and c[3]==c[4]==1
assert D3[3]!=D3[4]
assert all(c[2]!=z for z in S)
print('old chain discrepancies, shared z/1 raw groups, and the one off-grid rough clock certified')

# A final unit forces this first appended clock by the ordinary bush.
w=1-4*d4/d3
assert all(w!=z for z in c)
assert P.fun(P.nodes(S+[w]),3)==0
w4=P.rule(S+[w],4)
assert w4[4]==0
f=((),)*4;uv=U(f);ep=2*uv[3]+uv[4]-3
H=[(u-z**5)/ep for u,z in zip(uv,c,strict=True)]
assert H==H0
assert c[8]==c[10]==S[3] and c[9]==c[11]==1
J=I[:]   # scalar representatives in the same order as S
assert [c[i]for i in J]==S
marked=P.dot(w4[:-1],[(c[i]-S[3])*(c[i]-w)*H[i] if c[i]!=1 else Z for i in J])
assert marked!=0
print('forced first appended nonunit clock',float(w))
print('unit-free fourth-Beta quadratic fifth-child mark is nonzero:',float(marked))
