"""Exact degree-preserved modular coprimality of the two pair norms."""
from fractions import Fraction as F
from runpy import run_path
from pathlib import Path
import numpy as np

v=run_path(str(Path(__file__).with_name("quartic_rank_three.py")))
w,solve=v["w"],v["solve"]
r,a,g=499,245,180
assert (5*a*a-5*a+1)%r==(5054*g*g-7434*g+2541)%r==0
def rat(x): return x.numerator*pow(x.denominator,-1,r)%r
def mod(x):
    x=w.K.c(x)
    return (rat(x.u)+a*rat(x.v))%r
def ev(poly,x):
    v=0
    for c in reversed(poly): v=(v*x+c)%r
    return v
C,B,P=list(map(mod,w.c8)),list(map(mod,w.b8)),list(map(mod,w.p)); t=C[5]
assert g not in C and ev(P,g) and t
H=[0]*5; H[-1]=P[-1]
for j in range(3,-1,-1): H[j]=(P[j+1]+g*H[j+1])%r
R=((pow((C[0]-g)%r,-1,r)+rat(F(5,16))*pow((1-g)%r,-1,r)
    -sum(x*pow(j+1,-1,r) for j,x in enumerate(H)))*pow(ev(P,g),-1,r))%r
U=[R]
for j in range(1,13): U.append((pow(j,-1,r)+g*U[-1])%r)
lam=[(U[j]-sum(b*pow(c,j,r)*pow((c-g)%r,-1,r) for c,b in zip(C,B)))%r
     for j in range(13)]
z=[(lam[j+2]-t*lam[j+1])%r for j in range(11)]
mat=[[z[i+j] for j in range(5)] for i in range(5)]
d,A=solve(mat,[-z[i+6] for i in range(5)],r)
_,B=solve(mat,[-z[i+5] for i in range(5)],r)
assert d==280
A=np.array(A+[0,1],dtype=np.int64); B=np.array(B+[1,0],dtype=np.int64)
ma=(np.r_[0,A]-t*np.r_[A,0])%r; mb=(np.r_[0,B]-t*np.r_[B,0])%r

# J2, after cancelling X*Y and performing monic division by X-Y.
N=np.zeros((10,10),dtype=np.int64)
for j,p in enumerate(P[1:]):
    for i,k,c in [(4,0,1),(3,1,-2),(3,0,-g),(2,1,2*g)]:
        N[i,k+j]=(N[i,k+j]+c*p)%r
        N[k+j,i]=(N[k+j,i]-c*p)%r
J=np.zeros_like(N)
for i in range(8,-1,-1): J[i]=(N[i+1]+np.r_[0,J[i+1][:-1]])%r
assert not np.any((N[0]+np.r_[0,J[0][:-1]])%r)
assert np.array_equal(J,J.T)
terms=[(int(i),int(j),int(J[i,j])) for i,j in np.argwhere(J)]
ix,iy=np.array([(i,j) for i in range(7) for j in range(i+1,7)]).T
I=np.eye(21,dtype=np.int64)
def det(M):
    M=M.copy(); s=1
    for j in range(21):
        rr=np.flatnonzero(M[j:,j])
        if rr.size==0: return 0
        k=j+rr[0]
        if j!=k:
            M[[j,k]]=M[[k,j]]
            s=-s
        d=int(M[j,j]); s=s*d%r
        row=M[j,j+1:]*pow(d,-1,r)%r
        M[j+1:,j+1:]=(M[j+1:,j+1:]-M[j+1:,j,None]*row)%r
    return s%r
def evaluations(tau):
    hull=(ma+tau*mb)%r
    C=np.diag(np.ones(6,dtype=np.int64),-1)
    C[:,-1]=-hull[:7]%r
    Q=[np.eye(7,dtype=np.int64),C]
    for _ in range(2,8): Q.append(Q[-1]@C%r)
    def wedge(i,j):
        return (Q[i][ix[:,None],ix[None,:]]*Q[j][iy[:,None],iy[None,:]]-
                Q[i][ix[:,None],iy[None,:]]*Q[j][iy[:,None],ix[None,:]])%r
    N=-(wedge(2,1)+wedge(1,2))%r
    D=(wedge(2,0)-4*wedge(1,1)+wedge(0,2))%r
    nn,dd=[I],[I]
    for _ in range(7):
        nn.append(nn[-1]@N%r)
        dd.append(dd[-1]@D%r)
    J3=sum(int(hull[j])*(nn[j]@dd[7-j]%r) for j in range(8))%r
    J2=sum(v*wedge(i,j) for i,j,v in terms)%r
    return det(J2),det(J3)
def trim(P):
    while P and not P[-1]: P.pop()
    return P
def interp(seq):
    coeff=np.zeros(len(seq),dtype=np.int64); B=np.array([1]); u=np.array(seq)
    for j in range(len(seq)):
        coeff[:len(B)]=(coeff[:len(B)]+u[0]*B)%r
        u=np.diff(u)%r
        B=(np.r_[0,B]-j*np.r_[B,0])*pow(j+1,-1,r)%r
    return trim(list(map(int,coeff)))
def rem(f,g):
    f=list(f); inv=pow(g[-1],-1,r)
    while len(f)>=len(g):
        q=f[-1]*inv%r; j=len(f)-len(g)
        for i,x in enumerate(g): f[j+i]=(f[j+i]-q*x)%r
        trim(f)
    return f
samples=[evaluations(tau) for tau in range(106)]
f=interp([x for x,y in samples[:25]])
g=interp([y for x,y in samples])
assert (len(f)-1,len(g)-1)==(24,105)
while g: f,g=g,rem(f,g)
assert len(f)==1 and f[0]
print("Pair norms mod499: degrees 24 and 105, gcd 1.")
