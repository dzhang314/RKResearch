"""Independent support and rooted roof guards for five arbitrary tail rows."""
from pathlib import Path
from os import environ
from hashlib import sha256
import importlib.util
repo=Path(environ.get('RK_RESEARCH_DIR',Path(__file__).resolve().parent.parent))
old=repo/'erk12-quadratic-h-grade-eight'
mf=(old/'MANIFEST.sha256').read_bytes()
assert sha256(mf).hexdigest()=='64cb652e641d89c0957903eb2d7fc140839c05d62e1a0601660abbe4ba1c470e'
for line in mf.decode().splitlines():
    sha,name=line.split()
    assert sha256((old/name).read_bytes()).hexdigest()==sha
sp=importlib.util.spec_from_file_location('quadratic_prior',old/'verify.py')
M=importlib.util.module_from_spec(sp);sp.loader.exec_module(M)
A14,q4,q5,raw,Wc,c,e,F,P,Z,O,Q,G2=(getattr(M,n)for n in ('A14','q4','q5','raw','Wc','c','e','F','P','Z','O','Q','G2'))
U=M.U
E=P.engine(A14)[1]
tau=(((),),);s=((),)*4
D=[z-x**3 for z,x in zip(E(tau),c,strict=True)]
uv=E(s);eps=2*uv[3]+uv[4]-3*e**5
assert eps!=0
H=[(z-x**5)/eps for z,x in zip(uv,c,strict=True)]
R=(1,2,5)
v0=[0,6,7,9,10,12]; oldhonest=v0+[13]
assert all(D[i]!=0 for i in R+raw) and all(D[i]==0 for i in oldhonest)
assert c[5]==c[6]
assert all(c[i]==e for i in raw)
assert all(H[i]==P.val(G2,c[i])for i in oldhonest)
assert len({str(c[i])for i in R+(raw[0],)})==4
assert all(x!=1 for x in c)
assert all(P.dot(A14[12],F(t)[:12])==P.dot(A14[13],F(t)[:13])
           for S in P.layers[:6]for t in S)
assert all(c[i]!=c[j]for i in (1,2)for j in oldhonest+list(raw))
S0=[c[j]for j in v0]+[e]
mass=P.rule(S0,3)
assert mass[-1]!=0
assert all(P.dot(mass,[x**j for x in S0])==P.beta(j,3)for j in range(9))
assert all(P.dot(mass,[x**j*P.val(G2,x)for x in S0])==0 for j in range(4))
assert P.dot(Wc,[H[i]for i in raw])==P.val(G2,e)
assert P.dot(Wc,[D[i]*H[i]for i in raw])==0
assert P.dot(M.TH3,[H[i]for i in raw])==0
md=P.dot(M.TH3,[D[i]*H[i]for i in raw])
assert md!=0
print('actual old D/H groups, scalar rule, nominal H marks, and nonzero mixed cubic read certified')

qb=P.lift(14,v0,mass[:-1])
for i,u in zip(raw,Wc,strict=True):qb[i]=u*mass[-1]
A0=P.adj(A14,qb)
A1=P.adj(A14,[q*x for q,x in zip(qb,c,strict=True)])
A2=P.adj(A14,[q*x*x for q,x in zip(qb,c,strict=True)])
chain=()
for _ in range(5):chain=(chain,)
assert P.size(chain)==6
v=F(chain)
k0=P.dot(A2,v)-P.beta(8,3)/6
kS=P.dot(q4,v)-4*P.dot(q5,v)-P.dot(A1,v)
kP=P.dot(A0,v)-P.dot(q4,v)
assert kP!=0
roof=lambda a,b:k0+(a+b)*kS+a*b*kP
S=[]
for x in S0+[c[i]for i in R]:
    if x not in S:S.append(x)
assert len(S)==9
assert all(roof(a,b)!=0 for i,a in enumerate(S)for b in S[i:])
print('all 45 pairs of old scalar or rough clocks have a nonzero chain-six roof residual')

x=-kS/kP
assert k0-kS*kS/kP!=0
assert roof(x,x)!=0
zz=c[5]
assert roof(e,zz)!=0
print('no free fresh scalar echo, no fresh doubled scalar clock, no doubly contacted z')
