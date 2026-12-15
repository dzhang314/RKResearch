"""Small modular gates, reusing the existing fixed-suffix input."""
from fractions import Fraction as F
from runpy import run_path
from pathlib import Path
from types import SimpleNamespace
w=SimpleNamespace(**run_path(str(Path(__file__).with_name("replay.py"))))
r,a=19,9
assert (5*a*a-5*a+1)%r==0
def mrat(x):
    return x.numerator*pow(x.denominator,-1,r)%r
def mod(x):
    x=w.K.c(x)
    return (mrat(x.u)+a*mrat(x.v))%r

Y=[1-c for c in w.c8]
G=w.mv(w.M8,w.Qlift)
assert w.rank(w.backward_flag(w.A8,Y,w.b8,4))==4
L6=w.backward_flag(w.A8,Y,w.b8,6)
assert w.dot(L6[-1],G)==F(-1,115200)
assert w.dot(L6[-1],w.P)==w.dot(L6[-1],w.T)==0

def solve(M,b):
    det=1
    n=len(M)
    M=[[x%r for x in row]+[y%r] for row,y in zip(M,b)]
    for j in range(n):
        k=next(i for i in range(j,n) if M[i][j])
        if k!=j:
            M[k],M[j]=M[j],M[k]
            det=-det
        p=M[j][j]
        det=det*p%r
        M[j]=[x*pow(p,-1,r)%r for x in M[j]]
        for i in range(n):
            if i!=j:
                z=M[i][j]
                M[i]=[(x-z*y)%r for x,y in zip(M[i],M[j])]
    return det,[row[-1] for row in M]

t=mod(w.c8[5]); assert t==17
p_t=sum(q*w.c8[5]**j for j,q in enumerate(w.p))
assert p_t==-(357+749*w.a)/1080 !=0
clocks=list(map(mod,w.c8))
weights=list(map(mod,w.b8))
h=[(pow(j+1,-1,r)-sum(b*pow(c,j,r) for b,c in zip(weights,clocks)))%r
   for j in range(12)]
z=[(h[j+2]-t*h[j+1])%r for j in range(10)]
def nodal(n):
    D,q=solve([[z[i+j] for j in range(n)] for i in range(n)],[-z[i+n] for i in range(n)])
    return D,q+[1]
D4,q4=nodal(4)
assert D4==4 and sum(x*z[j+4] for j,x in enumerate(q4))%r==8
D5,q5=nodal(5)
assert D5==13 and q5==[10,9,2,9,11,1]
M=[(x-t*y)%r for x,y in zip([0]+q5,q5+[0])]
assert M==[1,9,13,1,12,13,1]

# Bivariate coefficients indexed first by Y degree, then by X degree.
p=list(map(mod,w.p))
N=[[0]*11 for _ in range(6)]
for j,x in enumerate(p): N[j][5]=(N[j][5]+x)%r
for iy,ix,c in [(5,0,6),(4,1,-15),(3,2,10)]:
    for j,x in enumerate(p):
        N[iy][ix+j]=(N[iy][ix+j]-c*x)%r
B=[[0]*11 for _ in range(5)]
B[-1]=N[-1].copy()
for i in range(3,-1,-1):
    assert B[i+1][-1]==0
    B[i]=[(N[i+1][j]+(B[i+1][j-1] if j else 0))%r for j in range(11)]
assert B[0][-1]==0
assert all((N[0][j]+(B[0][j-1] if j else 0))%r==0 for j in range(11))

powers=[[1,0,0,0,0,0]]
for _ in range(15):
    high=powers[-1][-1]
    powers.append([(x-high*y)%r for x,y in zip([0]+powers[-1][:-1],M)])
columns=[]
for j in range(6):
    for i in range(6):
        col=[0]*36
        for iy,row in enumerate(B):
            for ix,c in enumerate(row):
                if c:
                    for y,b in enumerate(powers[j+iy]):
                        for x,a in enumerate(powers[i+ix]):
                            col[6*y+x]=(col[6*y+x]+c*a*b)%r
        columns.append(col)
assert solve(columns,[0]*36)[0]==3  # transposing leaves the determinant unchanged
print("Six-label residual 8; seven-label pair determinant 3 (modulo 19).")
