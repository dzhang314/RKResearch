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

def solve(M,b,r=r):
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

# The single-dirty two-layer core: no earlier fully clean peer at t.
Jp=w.primitive(w.p)
assert G[0]-sum(q*w.c8[0]**j for j,q in enumerate(Jp))/w.delta == F(-231,256)
fixed=[0,1,2,3,4,7]  # both repeated raw rows are core-dirty
x_fixed=2*t%r
assert x_fixed==15
h2=[(pow(j+1,-1,r)-sum(weights[i]*pow(clocks[i],j,r) for i in fixed))%r
    for j in range(12)]
z2=[(h2[j+2]-x_fixed*h2[j+1])%r for j in range(10)]
def fixed_nodal(n):
    D,q=solve([[z2[i+j] for j in range(n)] for i in range(n)],[-z2[i+n] for i in range(n)])
    return D,q+[1]
D4,q4=fixed_nodal(4)
assert D4==7 and sum(c*z2[j+4] for j,c in enumerate(q4))%r==11
D5,q5=fixed_nodal(5)
assert D5==1 and q5==[13,13,13,18,17,1]
px=sum(c*pow(x_fixed,j,r) for j,c in enumerate(p))%r
f=[pow(x_fixed,5,r)*c%r for c in p]
for j,c in [(5,6),(4,-15*x_fixed),(3,10*x_fixed*x_fixed)]:
    f[j]=(f[j]-c*px)%r
ypowers=[[1,0,0,0,0]]
for _ in range(9):
    high=ypowers[-1][-1]
    ypowers.append([(c-high*q)%r for c,q in zip([0]+ypowers[-1][:-1],q5)])
columns=[[sum(c*ypowers[i+j][k] for j,c in enumerate(f))%r
          for k in range(5)] for i in range(5)]
assert solve(columns,[0]*5)[0]==4
print("Two-layer fixed-node case: six-label residual 11, pair determinant 4 (modulo 19).")

# The quartic-rank-four / three-dirty-label rational residual.
K=w.K
qv=[w.b8[i]*(w.Qlift[i]-sum(c*w.c8[i]**j for j,c in enumerate(w.p)))
    for i in range(1,5)]
assert all(x!=0 for x in qv)
numer=[K() for _ in range(4)]
for i,weight in enumerate(qv):
    term=[weight]
    for j,c in enumerate(w.c8[1:5]):
        if i!=j: term=w.poly_mul(term,[-c,K(1)])
    numer=[x+y for x,y in zip(numer,term)]
assert numer==[F(2541,10240),F(-7434,10240),F(5054,10240),0]

prime,a31,gamma=31,3,11
assert (5*a31*a31-5*a31+1)%prime==0
assert (5054*gamma*gamma-7434*gamma+2541)%prime==0
def mod31(x):
    x=K.c(x)
    return (x.u.numerator*pow(x.u.denominator,-1,prime)+
            a31*x.v.numerator*pow(x.v.denominator,-1,prime))%prime
def syn(poly):
    q=[0]*(len(poly)-1)
    q[-1]=poly[-1]
    for j in range(len(q)-2,-1,-1): q[j]=(poly[j+1]+gamma*q[j+1])%prime
    return q,(poly[0]+gamma*q[0])%prime
def area(poly):
    return sum(c*pow(j+1,-1,prime) for j,c in enumerate(poly))%prime
def ev(poly,x):
    return sum(c*pow(x,j,prime) for j,c in enumerate(poly))%prime

c31,b31=list(map(mod31,w.c8)),list(map(mod31,w.b8))
assert gamma not in c31
H,pg=syn(list(map(mod31,w.p)))
assert pg==6
resol=((pow((c31[0]-gamma)%prime,-1,prime)+5*pow(16,-1,prime)*pow((1-gamma)%prime,-1,prime)-area(H))*pow(pg,-1,prime))%prime
assert resol==6
h31=[(pow(j+1,-1,prime)-sum(b*pow(c,j,prime) for b,c in zip(b31,c31)))%prime
     for j in range(12)]
t31=c31[5]
z31=[(h31[j+2]-t31*h31[j+1])%prime for j in range(10)]
D,q=solve([[z31[i+j] for j in range(5)] for i in range(5)],[-z31[i+5] for i in range(5)],prime)
assert D==18 and q==[8,29,3,4,17]
N=w.poly_mul(q+[1],[0,-t31,1])
quot,rem=syn(N)
res=(area(quot)+rem*resol-sum(b*ev(N,c)*pow((c-gamma)%prime,-1,prime) for b,c in zip(b31,c31)))%prime
assert res==22
print("Quartic rank four, three dirty labels: rational seven-label residual 22 modulo 31.")
