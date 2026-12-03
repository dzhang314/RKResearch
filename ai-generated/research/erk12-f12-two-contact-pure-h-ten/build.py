"""Exact rational two-contact 19-row candidate: distinct physical h and bad unit copies."""
from fractions import Fraction as F
from pathlib import Path
from importlib.util import spec_from_file_location,module_from_spec
from itertools import combinations
from hashlib import sha256
from math import prod
from os import environ
import sympy as S

here=Path(__file__).resolve().parent
R=Path(environ.get("RK_RESEARCH_DIR",here.parent))
oldp=R/"erk12-f12-six-eval-seventh-release"
m=(oldp/"MANIFEST.sha256").read_bytes()
assert sha256(m).hexdigest()==(here/"prior.sha256").read_text().strip()
for rec in m.decode().splitlines():
    h,n=rec.split()
    assert sha256((oldp/n).read_bytes()).hexdigest()==h
sp=spec_from_file_location("f12pinned",oldp/"head.py")
oldh=module_from_spec(sp);sp.loader.exec_module(oldh)
I=oldh.I; val=oldh.pval; dot=oldh.dot; pad=oldh.pad; nodal=oldh.nodal; mul=oldh.mul
Z,O=F(0),F(1)

def den(x,nodes):return prod(x-y for y in nodes if x!=y)

def active_old():
    return oldh.build(theta=F(5,2),sigma=F(2,3),rho=O,x=F(4,3),y=F(3,4),hh=F(1,2))

def solve(M,y):
    v=S.Matrix(M).inv()*S.Matrix(y)
    return list(map(F,v))

def frame(known=None,order=None,lambda_h=F(1,5),lambda_z=F(1,7),emit=False):
    A,D11,D,old,mu,q,_=active_old()
    z,h=old[1],old[-1]
    assert z==O and h==F(1,2)
    K=nodal(old)
    if known is None:known=tuple(map(F,("1/10","1/5","3/10","4/5")))
    C=mul(K,nodal(known))
    k=I(C)
    assert k
    u=I([Z]+C)/k
    off=list(known)+[u]
    if order is not None:off=[off[i]for i in order]
    nn=old+off
    assert len(set(nn))==11
    masses=[I(nodal(nn[:i]+nn[i+1:]))/den(x,nn) for i,x in enumerate(nn)]
    b0=masses[:6]
    lam=masses[6:]+[lambda_h,lambda_z]
    b0[1]-=lambda_z;b0[-1]-=lambda_h
    raw=off+[h,z]
    assert all(lam)
    for k in range(12):
        assert dot(b0,[x**k for x in old])+dot(lam,[x**k for x in raw])==O/(k+1)
    bad=old[1:-1]
    Lgood=off+[z]
    card=[[v/den(x,Lgood)for v in nodal(Lgood[:i]+Lgood[i+1:])]for i,x in enumerate(Lgood)]
    U=[]
    for p in range(3):
        q0=[sum(w*m[p]*val(f,t)for w,m,t in zip(b0[1:-1],mu,bad,strict=True))/w
               for w,f in zip(lam[:5]+lam[-1:],card,strict=True)]
        U.append(q0[:5]+[Z,q0[-1]])
        for j in range(6):
            assert dot(lam,[x**j*u for x,u in zip(raw,U[-1],strict=True)])==sum(w*x**j*m[p]
                  for w,x,m in zip(b0[1:-1],bad,mu,strict=True))
    le=[]
    for i,s in enumerate(bad,1):
        le.append([x/den(s,old) for x in nodal(old[:i]+old[i+1:])])
    reads=[[val(K,c)for c in raw]]+[
        [u+sum(v[j]*val(f,c) for v,f in zip(mu,le,strict=True))
                 for c,u in zip(raw,U[j],strict=True)]for j in range(2)]
    assert all(r[5]==0 for r in reads)
    F0=[[u*w for u,w in zip(a,lam,strict=True)]for a in reads]
    minor=S.Matrix([r[:3]for r in F0]).det()
    assert minor
    if emit:
        print("literal two-contact raw list",*[str(x)for x in raw])
        print("exact degree-11 scalar rule; true nodal moment zero; all seven individual raw weights nonzero")
        print("exact 6+6+6 pure moments; raw honest h has no old actuator; actual six-offsite triple source minor nonzero")
    return A,D,old,raw,b0,lam,mu,q,U,reads,F0

def build(emit=False,known=None,order=None):
    A,D,old,raw,b0,lam,mu,q,U,reads,F0=frame(known,order,emit=emit)
    h=raw[-2];u=1-h
    t=[(1-x)/u for x in raw]
    M=[[Z]*7 for i in range(7)]
    a,b=t[4],t[3]
    v4=a**2/2
    v3=Z
    v0=solve([r[:3]for r in F0],[-r[4]*v4-r[3]*v3 for r in F0])
    v=v0+[v3,v4]
    for j,vv in enumerate(v):M[5][j]=vv
    M[4][3]=(b*b/2-v3)/a
    e4=v4-a**3/3
    e3=a*a*M[4][3]+v3-b**3/3
    e0=solve([r[:3]for r in F0],[-r[4]*e4-r[3]*e3 for r in F0])
    for i in range(3):
        M[3][i],M[4][i]=solve([[b,a],[b*b,a*a]],[t[i]**2/2-v[i],e0[i]+t[i]**3/3-v[i]])
    for i in range(6):
        M[6][i]=t[i]-sum(M[j][i]for j in range(i+1,6))
    B=[[M[j][i]*u*lam[i]/lam[j] for i in range(j)]for j in range(7)]
    d=[sum(lam[j]*(1-raw[j])*B[j][i]for j in range(i+1,7))-lam[i]*(1-raw[i])**2/2 for i in range(7)]
    d2=[sum(lam[j]*(1-raw[j])**2*B[j][i]for j in range(i+1,7))-lam[i]*(1-raw[i])**3/3 for i in range(7)]
    dB=[sum(d[j]*B[j][i]for j in range(i+1,7))for i in range(7)]
    assert d==[Z]*5+[-lam[-2]*u*u/2,Z] and d[5]
    for i,x in enumerate(raw):
        assert sum(lam[j]*B[j][i]for j in range(i+1,7))==lam[i]*(1-x)
    assert all(dot(v,r)==0 for v in (dB,d2) for r in reads)
    for i,x in enumerate(raw):
        rr=[I(f,x)-sum(B[i][j]*val(f,raw[j])for j in range(i))+
            sum(U[k][i]*q[k][j]for k in range(3))for j,f in enumerate(zip(*D,strict=True))]
        A.append(rr+B[i])
        assert sum(A[-1])==x
    b=[Z]*12
    for i,w in zip((0,7,8,9,10,11),b0,strict=True):b[i]=w
    b+=lam
    assert [len(r)for r in A]==list(range(19))
    assert len({tuple(pad(r,19))for r in A})==19
    if emit:print("19 distinct strict rows, canonical first and exclusively penultimate honest second deviation; true two cost-three source reads")
    return A,b

if __name__=="__main__":build(True)
