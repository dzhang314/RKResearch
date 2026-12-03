"""Exact rational 12-row release and three original chronological contrasts."""
from hashlib import sha256
from pathlib import Path
from fractions import Fraction as F
from importlib.util import spec_from_file_location, module_from_spec
from itertools import combinations
from os import environ
import sympy as S

here=Path(__file__).resolve().parent
R=Path(environ.get("RK_RESEARCH_DIR",here.parent))
name="erk12-f9-free-sigma-quadratic-projection"
prior=here.parent/name
if not prior.is_dir():prior=R/name
m=(prior/"MANIFEST.sha256").read_bytes()
assert sha256(m).hexdigest()==(here/"prior.sha256").read_text().strip()
for ln in m.decode().splitlines():
    h,n=ln.split()
    assert sha256((prior/n).read_bytes()).hexdigest()==h
sp=spec_from_file_location("pinned_f9",prior/"build.py")
p9=module_from_spec(sp)
sp.loader.exec_module(p9)

Z=F(0)
ONE=F(1)
def pad(p,n):
    return p+[Z]*(n-len(p))
def pval(p,x):
    s=Z
    for v in reversed(p):
        s=s*x+v
    return s
def I(p,x=ONE):
    return sum(v*x**(i+1)/(i+1) for i,v in enumerate(p))
def mul(a,b):
    c=[Z]*(len(a)+len(b)-1)
    for i,v in enumerate(a):
        for j,w in enumerate(b):
            c[i+j]+=v*w
    return c
def nodal(nodes):
    r=[ONE]
    for s in nodes:r=mul(r,[-s,ONE])
    return r
def dot(a,b):
    return sum(q*v for q,v in zip(a,b))
def det(a,b):
    return a[0]*b[1]-a[1]*b[0]
def e(D,u):
    return [pval(list(t),u) for t in zip(*D,strict=True)]
def ints(D,u):
    return [I(list(t),u) for t in zip(*D,strict=True)]
def add_cov(D,h,q):
    return [[v+h[i]*z for v,z in zip(r,q,strict=True)] for i,r in enumerate(D)]
def expand(D,n):
    return [pad(r,n) for r in D]

def build(emit=False,theta=F(5,2),sigma=F(1,2),x=F(4,3),y=F(3,4),rho=F(2,5),hh=F(1,2),tap=F(0)):
    A,D9,ss=p9.build(theta,sigma)
    assert ss==[Z,ONE,sigma]
    assert len({Z,ONE,sigma,x,y})==5 and rho and hh not in [rho*s for s in ss+[x,y]]
    a=(12*theta**2-45*theta+40)/(15*(theta-2)**2)
    v=theta*a
    b=2/theta
    w=v**3*(3*v*v-15*v+20)/16
    K3=nodal(ss)
    row=[pval(K3,a)*a**j-w*pval(K3,b)*b**j for j in range(3)]
    k=next(j for j in range(3) if row[j])
    model=[]
    for i in range(3):
        if i!=k:
            p=[Z]*3
            p[i]=ONE
            p[k]=-row[i]/row[k]
            model.append(mul(K3,p))
    V=[list(map(lambda p:pval(p,u),model)) for u in [x,y]]
    D=det(*V)
    assert D
    h1=[(V[1][1]*u-V[1][0]*v)/D for u,v in zip(*model,strict=True)]
    h2=[(-V[0][1]*u+V[0][0]*v)/D for u,v in zip(*model,strict=True)]
    q1=[-u for u in e(D9,x)]+[ONE,Z]
    q2=[-u for u in e(D9,y)]+[Z,ONE]
    A.extend([ints(D9,x),[u+tap*z for u,z in zip(ints(D9,y)+[Z],q1[:-1],strict=True)]])
    D11=add_cov(add_cov(expand(D9,11),h1,q1),h2,q2)
    A=[[rho*u for u in r] for r in A]
    D11=[[u/rho**j for u in r] for j,r in enumerate(D11)]
    ids=[0,7,8,9,10,11]
    old=[rho*s for s in ss+[x,y]]+[hh]
    K5=nodal(old[:-1])
    moment=I(K5,hh)
    assert moment
    v=I([Z]+K5,hh)/moment
    P=mul(K5,[-v,ONE])
    p=pval(P,hh)
    assert p and I(P,hh)==0
    p=[c/p for c in P]
    q3=[-u for u in e(D11,hh)]+[ONE]
    q1,q2=pad(q1,12),pad(q2,12)
    A.append(ints(D11,hh))
    D12=add_cov(expand(D11,12)+[[Z]*12],p,q3)
    mu=[]
    for i,s in zip(ids[1:-1],old[1:-1],strict=True):
        mu.append([rho*I(h1,s/rho)-(i==10)*rho*tap,rho*I(h2,s/rho),I(p,s)])
    assert all(det(u[:2],v[:2]) for u,v in combinations(mu,2))
    assert S.Matrix(mu).rank()==3
    for i,s in zip(ids,old,strict=True):
        assert sum(A[i])==s
        assert e(D12,s)==[ONE if i==j else Z for j in range(12)]
        m=mu[ids.index(i)-1] if i not in [0,11] else [Z]*3
        rhs=[sum(m[k]*q[j] for k,q in enumerate([q1,q2,q3]))for j in range(12)]
        assert [a-b for a,b in zip(ints(D12,s),pad(A[i],12),strict=True)]==rhs
    assert [len(r)for r in A]==list(range(12))
    assert len({tuple(pad(r,12)) for r in A})==12
    if emit:
        print("literal twelve distinct strict rows; six evaluation sites",*[str(s)for s in old])
        print("four physical old primitive discrepancies in three modes; original origin and half-clock primitive rows")
        print("old h denominator nonzero",moment,"correction root",v,"normalized evaluation denominator",pval(P,hh))
        print("all six two-mode old minors and at least one 3-mode old minor exactly nonzero")
    return A,D11,D12,old,mu,[q1,q2,q3],p

if __name__=="__main__":build(True)
