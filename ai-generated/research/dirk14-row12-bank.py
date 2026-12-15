"""Exact local bank: demonstrates a rank barrier, not an RK tableau."""
from fractions import Fraction as F

def mul(p,q):
    v=[F(0)]*(len(p)+len(q)-1)
    for i,a in enumerate(p):
        for j,b in enumerate(q):v[i+j]+=a*b
    return v

def poly(nodes):
    p=[F(1)]
    for t in nodes:p=mul(p,[-t,F(1)])
    return p

def ev(p,t):return sum(a*t**i for i,a in enumerate(p))
def moment(p,power=0):return sum(a/F(i+1+power) for i,a in enumerate(p))
def dot(x,y):return sum(a*b for a,b in zip(x,y))
def plus(x,y):return [a+b for a,b in zip(x,y)]
def scale(a,x):return [a*b for b in x]
def rank(cols):
    vectors=[list(map(F,v)) for v in cols]
    used=0
    for i in range(len(vectors[0])):
        j=next((j for j in range(used,len(vectors)) if vectors[j][i]),None)
        if j is None:continue
        vectors[used],vectors[j]=vectors[j],vectors[used]
        v=vectors[used]
        for j in range(used+1,len(vectors)):
            vectors[j]=plus(vectors[j],scale(-vectors[j][i]/v[i],v))
        used+=1
    return used

# Interpolatory quadrature for x dx through degree eight, with weight
# 1/56 at one. Choose the eighth nonterminal clock by a linear equation.
nodes=[F(i,8) for i in [1,2,0,3,4,5,6]]
T=poly(nodes)
normal=ev(T,1)
I0=moment(T,1)/normal
I1=moment(T,2)/normal
xi=(I1-F(1,56))/(I0-F(1,56))
nodes=nodes+[xi,F(1)]
assert len(set(nodes))==9
om=[moment(P,1)/ev(P,t) for i,t in enumerate(nodes)
    for P in [poly(nodes[:i]+nodes[i+1:])]]
assert om[-1]==F(1,56)
assert all(om)
assert all(sum(B*x**k for B,x in zip(om,nodes))==F(1,k+2) for k in range(9))
b=om[:]   # Use these nonzero local weights; then R is the constant profile.
R=[F(1)]*9
a=nodes[0]
e=[F(i==8) for i in range(9)]
C=lambda u:[a*b for a,b in zip(nodes,u)]
w=plus(C(R),scale(-a,R))
# R, w and their primitives represent x, (x-a)x, x²/2, x³/3-a*x²/2.
V=plus(scale(F(1,3),C(C(R))),scale(-a/2,C(R)))
AR=scale(F(1,2),C(R))
W=[R,C(R),C(C(R)),e]
assert rank(W)==4 and rank(W+[w,C(w),V,AR])==4
assert R[0]!=0 and w[0]==0 and V[0]!=0
for k in range(7):
    reads=[bi*c**k for bi,c in zip(b,nodes)]
    assert dot(reads,R)==F(1,k+2)
    assert dot(reads,w)==F(1,k+3)-a/F(k+2)
    assert dot(reads,C(w))==F(1,k+4)-a/F(k+3)
    assert dot(reads,AR)==F(1,2*(k+3))
    assert dot(reads,V)==F(1,3*(k+4))-a/F(2*(k+3))
    assert dot(reads,e)==F(1,56)
# z really starts at row h=12, not just at a later stage. Its scalar
# reads vanish through degree five (and even through degree seven).
z=[1/(bi*ev(poly(nodes[:i]+nodes[i+1:]),c))
   for i,(bi,c) in enumerate(zip(b,nodes))]
z=scale(V[0]/z[0],z)
assert all(sum(bi*zi*c**k for bi,zi,c in zip(b,z,nodes))==0 for k in range(8))
assert z[0]==V[0]!=0
AW=plus(V,scale(-1,z))
# An actual triangular primitive on the nine sites with the two prescribed
# columns; its remaining action does not assert any RK stage conditions.
N=[[F(0)]*9 for k in nodes]
N[0][0]=AR[0]/R[0]
for i in range(1,9):
    N[i][1]=AW[i]/w[1]
    N[i][0]=(AR[i]-N[i][1]*R[1])/R[0]
assert all(dot(row,R)==ar and dot(row,w)==aw for row,ar,aw in zip(N,AR,AW))
assert all(row[-1]==0 for row in N)
assert rank(W+[C(X) for X in W])==5
assert rank(W+[C(C(w))])==5
assert rank(W+[C(V)])==5
assert rank(W+[z])==5
assert rank(W+[plus(C(C(w)),scale(-3,C(V)))])==4
assert rank([R,w,e])==3
assert rank([C(R),C(w),C(e)]+W)==4
print('pass: xi =',xi,', nonzero endpoint masses, 9 moments, genuine taps, one clock exit, two unpaid marked rows')
