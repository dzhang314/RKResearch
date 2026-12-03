"""Literal safe bush10 on a freshly normalized nonzero proportional raw pair."""
from pathlib import Path
from os import environ
from hashlib import sha256
from math import comb
import sys
P=Path(__file__).resolve().parent
R=Path(environ.get("RK_RESEARCH_DIR",P.parent))
B=R/"erk12-f15-rough-w-first-old-contact-nineteen-ten"
m=(B/"MANIFEST.sha256").read_bytes()
assert sha256(m).hexdigest()=="758eadd3b28388c356112a16c911a965d93a38ba227b54a63eb4d51b645ad017"
for ln in m.decode().splitlines():
    h,n=ln.split()
    assert sha256((B/n).read_bytes()).hexdigest()==h
sys.path.insert(0,str(B))
from tableau import build,ar,O,Z,integ,dot,val,zr,nz
from rooted import phi_stage,phi_vec,density
sys.path.pop(0)

def actual():
    AA,b,rec=build()
    D,Q,old,mu,U,LP,raw,lam,V,UU,_,_=rec
    A=AA[:15]
    T=[O-u for u in raw]
    a,b0,s,_=T
    sigma=ar("1/10")
    M=[[Z]*4 for _ in range(4)]
    M[2][1]=b0*b0*(O/2-sigma*b0/3)/nz(s*(O-sigma*s))
    M[2][0]=-ar(".23")
    M[1][0]=(a*a*(O/2-sigma*a/3)-s*(O-sigma*s)*M[2][0])/nz(b0*(O-sigma*b0))
    for i in range(3):M[3][i]=T[i]-sum(M[j][i]for j in range(3))
    N=[[v*lam[i]/l for i,v in enumerate(row)]for row,l in zip(M,lam,strict=True)]
    dd=[]
    for k in range(3):
        dd.append([sum(lam[j]*T[j]**k*N[j][i]for j in range(4))-lam[i]*T[i]**(k+1)/(k+1)
                   for i in range(4)])
    for v in dd[0]:zr(v)
    for va,vb in zip(dd[1][:2],dd[2][:2],strict=True):zr(va-sigma*vb)
    K=U["K9"]
    Q0=nz(dot(dd[2][:2],[val(K,u)for u in raw[:2]]))
    for j,c in enumerate(raw):
        row=[v-sum(N[j][i]*val(p,raw[i])for i in range(j))+sum(x[j]*y[l]for x,y in zip(UU,Q,strict=True))
             for l,(v,p) in enumerate(zip(integ(D,c),zip(*D,strict=True),strict=True))]
        A.append(row+N[j][:j]);zr(sum(A[-1])-c)
    return A,b,D,raw,K,sigma,Q0

def check(name,φ,A,b,D,raw,K,sigma,Q0):
    p=φ(A);t=((),)*9
    z=p(t)
    P=[dot(r,z[:15])for r in D]
    f=[z[15+i]-val(P,c)for i,c in enumerate(raw)]
    for v,c in zip(f,raw,strict=True):zr(v-val(K,c))
    def E(t):return dot(b,p(t))-O/density(t)
    def m(t,j,h=False):
        return sum((-1)**k*comb(j,k)*E(tuple(sorted(((t,)if h else t)+((),)*k)))for k in range(j+1))
    u=m(t,1,True)-m(t,2)/2
    zr(u-sigma*Q0);nz(u)
    print(name,"safe bush10 actual size12 comparison",u.str(20),"= sigma times nonzero rho K9")

if __name__=="__main__":
    data=actual()
    check("graft + scalar",phi_stage,*data)
    check("multisets + vectors",phi_vec,*data)
