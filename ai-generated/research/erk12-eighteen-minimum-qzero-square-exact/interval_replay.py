"""Independent integer exact interval replay for both 4-by-4 ranks."""
from itertools import combinations, permutations
from functools import reduce
coeff=(-1,20,-120,300,-330,132)
lobatto_floor=(84888051860,265575603264,499999999999,734424396735,915111948139)
def root_box(i,den):
    if i==2:return (den//2-1,den//2+1)
    scale=den//10**12
    lo=lobatto_floor[i]*scale; hi=lo+scale
    def numerator(n):
        return sum(a*n**j*den**(5-j) for j,a in enumerate(coeff))
    start=numerator(lo)>0
    assert start!=(numerator(hi)>0)
    while hi-lo>1:
        mid=(lo+hi)//2
        if (numerator(mid)>0)==start: lo=mid
        else: hi=mid
    assert numerator(lo)*numerator(hi)<0
    return lo,hi
class I:
    scale=10**12
    def __init__(self,*args): self.l,self.h = args if len(args)==2 else (args[0]*self.scale,)*2
    def __repr__(self):return f"({self.l}, {self.h})"
    def __add__(self,x):
        if not isinstance(x,I):x=I(x)
        return I(self.l+x.l,self.h+x.h)
    __radd__=__add__
    def __neg__(self): return I(-self.h,-self.l)
    def __sub__(self,x):return self+-x
    def __mul__(self,x):
        if not isinstance(x,I):x=I(x)
        li=[u*v for u in (self.l,self.h) for v in (x.l,x.h)]
        return I(min(li)//self.scale,-((-max(li))//self.scale))
    __rmul__=__mul__
    def __pow__(self,n):
        x=I(1)
        for _ in range(n):x=x*self
        return x
    def good(self):return self.l>0 or self.h<0
def det(A):
    n=len(A)
    if n==1:return A[0][0]
    return sum((-1)**j*A[0][j]*det([row[:j]+row[j+1:] for row in A[1:]]) for j in range(n))
def lin(x): return [(420//(j+2))*x**(j+2) for j in range(5)]
def JXD(x):return sum(a*t for a,t in zip(coeff,lin(x)+[(420//7)*(x**7)]))
def JDX(x):return sum(a*(420//(j+1))*x**(j+1) for j,a in enumerate(coeff))
def row_data(a,b,nozero):
    F = lin(a); G=lin(b)
    H = JXD(a); K=JXD(b)
    def latest(x,j,J):return (420//(j+3))*x**(j+3)-a*J[j]
    N = [latest(a,j,F)*K - latest(b,j,G)*H for j in range(5)]
    if not nozero:return [F,N]
    M = [(420//(j+1))*a**(j+1)+(JDX(a) if j==0 else I(0)) for j in range(5)]
    return [F,M,N]
def dot(u,v):return sum(x*y for x,y in zip(u,v))
def kernel(C):
    n=len(C); M=[row[:n] for row in C]; d=det(M)
    B=[]
    for j in range(n,5):
        B.append([-det([row[:i]+[C[t][j]]+row[i+1:] for t,row in enumerate(M)]) for i in range(n)]
          +[d if i==j else I(0) for i in range(n,5)])
    return d,B
def compute(xs,ia,ib,nozero):
    a=xs[ia]; b=xs[ib]
    d,ker=kernel(row_data(a,b,nozero))
    def F(x,B):return dot(lin(x),B)
    def val(x,B):return sum(v*x**j for j,v in enumerate(B))
    vs=[x for j,x in enumerate(xs) if j != ia]
    M=[]
    for tri in combinations(vs,3):
        row=[]
        for u,v in ((1,0),(1,1),(1,-1),(0,1)):
            if nozero:
                p=[u*x+v*y for x,y in zip(ker[0],ker[1])]
                L=[(x-a)*val(x,p) for x in tri]
                rows=[[F(x,p),q,x*q] for x,q in zip(tri,L)]
            else:
                rows=[[u*F(x,p)-v*(420*(x*((x-a)*val(x,p)))) for p in ker] for x in tri]
            row.append(det(rows))
        M.append(row)
    return d,det(M)

I.scale=10**55
roots=[I(*root_box(i,I.scale)) for i in range(5)]

def polynomial_numerator(a,d):
    return sum(q*a**j*d**(5-j) for j,q in enumerate(coeff))

for i,u in enumerate(roots):
    assert 0<u.l<u.h<I.scale
    assert polynomial_numerator(u.l,I.scale)*polynomial_numerator(u.h,I.scale)<0
    if i: assert roots[i-1].h<u.l

for version in (False,True):
    data=[compute(roots,a,b,version) for a,b in permutations(range(5),2)]
    assert len(data)==20 and all(d.good() and h.good() for d,h in data)
    print("no early zero" if version else "early zero",
          "20 exact ordered pairs; pivot signs", [1 if d.l>0 else -1 for d,h in data],
          "square signs",[1 if h.l>0 else -1 for d,h in data])
