"""Exact support, moment, and mixed-mark guards for the rational quartet veto."""
from pathlib import Path
from os import environ
from hashlib import sha256
from math import comb
import importlib.util
from flint import fmpq as Q, fmpq_poly as PP
root=Path(environ.get('RK_RESEARCH_DIR',Path(__file__).resolve().parent.parent))
old=root/'erk12-raw-quartet-rational-seventeen'
mf=(old/'MANIFEST.sha256').read_bytes()
assert sha256(mf).hexdigest()=='59b283c71bf704697bf29b7cd332b5a420552cf22b1ebb353b28de51c6c2f138'
for line in mf.decode().splitlines():
    sha,name=line.split()
    assert sha256((old/name).read_bytes()).hexdigest()==sha
sp=importlib.util.spec_from_file_location('quartet_source',old/'verify.py')
M=importlib.util.module_from_spec(sp)
sp.loader.exec_module(M)
P=M.P;Z=Q(0);O=Q(1)
h,w,r,a=Q(1,5),Q(3,2),Q(1,4),Q(3,5)
A14,r3,q4,q5,W,raw=M.calc(h,w,r,a,Q(37,100),Q(83,100))
e,z,b,G,B=M.square_model(h,w,r,a)
def shape(q):
    v=sum(q[i]for i in raw)
    return v,q[raw[-1]]-v*W[-1]
g3,g4,g5=map(shape,(r3,q4,q5))
mat=M.QM([[g3[k],-4*g4[k]]for k in range(2)])
p,s=M.col_as_arr(mat.solve(M.QM([[-20*v]for v in g5])))
x=e;y=2-s-x
assert (1-x)*(1-y)==p
s2=[(1-x)*(1-y)*u-4*(2-x-y)*v+20*w for u,v,w in zip(r3,q4,q5,strict=True)]
assert all(s2[i]==0 for i in raw)
C14=P.clocks(A14)
q3=[p/((c-x)*(c-y)) if i not in raw else Z for i,(p,c) in enumerate(zip(s2,C14,strict=True))]
m0=P.beta(0,3)-sum(q3,Z);m1=P.beta(1,3)-P.dot(q3,C14)
ny=(m1-x*m0)/(y-x);q3+=[m0-ny,ny]
s1=[q*(c-y)for q,c in zip(q3[:-1],C14+[x],strict=True)]
A15=M.add(A14,s1,[(1-y)*u-4*v for u,v in zip(q4,q5,strict=True)])
A16=M.add(A15,q3,P.pad(q4,15))
q2=[3*q/(1-c)for q,c in zip(q3,P.clocks(A16),strict=True)]
q2+=[P.beta(0,2)-sum(q2,Z)]
A17=M.add(A16,q2,q3)
M.grow_layers(10)
assert P.check(A17,q2,2,10)==P.unscaled(A17,q2,2,10)==1205

c=P.clocks(A17);F,U=P.engine(A17)
only=(1,2,5)
active=[i for i in range(17)if i not in raw+only]
assert len({c[i]for i in active})==10
assert c[16]==1 and q2[16]!=0
assert all(q2[i]==0 for i in raw+only)
assert c[14]==e and all(c[i]!=e for i in active if i!=14)
assert len({c[i]for i in only}|{e,O})==5
tau=(((),),); f=((),)*4
D=[u-x**3 for u,x in zip(U(tau),c,strict=True)]
assert [D[i]for i in raw]==[h**3*x for x in (4,-8,-20,-32)]
assert all(D[i]!=0 for i in only)
assert all(D[i]==0 for i in active)
assert all(c[i]==e for i in raw)
print('all four raw clock groups, four distinct e discrepancies, and the ten genuine clocks certified')

# The two marked products used in the proof are equality combinations
# of original rooted profiles, not alternative polynomial conditions.
for k in (1,2,3):
    for j in range(12-(3*k+1)):
        trees=[tuple(sorted([tau]*i+[()]*(3*(k-i)+j)))for i in range(k+1)]
        assert all(P.size(t)==3*k+j+1 for t in trees)
        src=[sum((-1)**(k-i)*comb(k,i)*F(t)[p]for i,t in enumerate(trees))for p in range(17)]
        assert src==[x**j*d**k for x,d in zip(c,D,strict=True)]
U5=U(f)
ep=2*U5[3]+U5[4]-3*e**5
assert ep!=0
H=[(u-c0**5)/ep for u,c0 in zip(U5,c,strict=True)]
for j in (0,1,2):
    ts=[tuple(sorted(g+[()]*j))for g in [[tau,f],[tau]+[()]*5,[f]+[()]*3,[()]*8]]
    assert all(P.size(t)==9+j for t in ts)
    assert [F(ts[0])[i]-F(ts[1])[i]-F(ts[2])[i]+F(ts[3])[i]for i in range(17)]==[
        x**j*d*h0*ep for d,h0,x in zip(D,H,c,strict=True)]
print('linear, square, cubic, and mixed D times H marks independently expanded as original trees')

wv=[P.val(P.nodes([Q(j)for j in range(4)if j!=i]),Q(1,3))/
    P.val(P.nodes([Q(j)for j in range(4)if j!=i]),Q(i))for i in range(4)]
Hv=[H[i]for i in raw]
eta=P.dot([-O,Q(3),Q(-3),O],Hv)
assert eta==Q(1,7)
mixed=sum(wi*D[i]*H[i]for wi,i in zip(wv,raw,strict=True))
assert mixed==-Q(32,14175)
assert mixed==2*h**3*P.val(P.nodes(list(map(Q,range(4)))),Q(1,3))*eta
print('original cubic interpolation mixed residual:',mixed,'third difference:',eta)

Gbar,rem=divmod(PP(B),PP([-e,O]))
assert rem==0
assert all(H[i]==Gbar(c[i])for i in active if i not in (14,16))
assert H[14]!=Gbar(e) and H[16]!=Gbar(O)
m=[P.fun(B,j)for j in range(1,6)]
assert m==[Q(-2148905,23916942),Q(-48354805,18368211456),Z,Z,Z]
for j in range(5):
    assert P.fun([Z]*j+B,1)==m[0]-2*j*m[1]
print('fixed rational weighted derivative signal at unit:',-2*m[1])
print('only the two allowed exceptional honest coordinates e and unit have amplitude deviations')
