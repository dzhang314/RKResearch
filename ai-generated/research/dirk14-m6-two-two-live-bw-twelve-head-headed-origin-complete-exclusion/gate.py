from fractions import Fraction as Q
from itertools import product
import sys
DIRECT=sys.argv[1]=='direct'

def dot(a,b):return sum(x*y for x,y in zip(a,b))
def correction(v,b):
    B1=dot(b,v); B2=dot(b,[x*x for x in v])
    F=Q(5); G=-F*B1/B2
    if DIRECT:
        K=[w*(F+G*x) for w,x in zip(b,v)]
        K[0]-=sum(K)
    else:
        K=[Q(0)]+[w*(F+G*x) for w,x in zip(b[1:],v[1:])]
        K[0]=-sum(K)
    assert dot(K,[Q(1)]*len(v))==dot(K,v)==0 and dot(K,[x*x for x in v])!=0
    assert all(k==w*(F+G*x) for k,w,x in zip(K[1:],b[1:],v[1:]))
    return F,G,K

for v0,v1,b0,b1,origin,extra in product((Q(-2),Q(4)),(Q(-3),Q(1)),
                                         (Q(3),Q(1)),(Q(-1),Q(2)),(Q(0),Q(9)),('none','singleton','pair')):
    if b0*v0*v0+b1*v1*v1==0:continue
    v=[Q(0),v0,v1];b=[origin,b0,b1]
    d=[Q(0)]*3; p=None
    if extra=='singleton':
        v.append(Q(8));b.append(Q(0));d.append(Q(0))
    if extra=='pair':
        v.extend([Q(9),Q(9)]); b.extend([Q(-6),Q(6)]);d.extend([Q(-7),Q(7)]);p=4
    F,G,K=correction(v,b)
    β=b[:];R=[u*w for u,w in zip(v,b)];U=K[:]
    if p is not None:
        if DIRECT:
            for vec in (β,R,U):
                t=vec[p]/d[p]
                for i,k in enumerate(d):vec[i]-=t*k
        else:
            for vec in (β,R,U):vec[3]+=vec[4];vec[4]=0
    for i in range(1,3):
        assert β[i] and U[i] and U[i]==F*β[i]+G*R[i]
    assert R[1]/β[1]!=R[2]/β[2]
    if extra!='none':assert β[3]==R[3]==U[3]==0
# Four distinct origin values, with the affine factor zero at a retained row or the lost pivot.
v=list(map(Q,(0,1,3,4)))
d=[]
for i,x in enumerate(v):
    h=Q(1)
    for j,y in enumerate(v):
        if i!=j:h*=x-y
    d.append(1/h)
assert [dot(d,[x**j for x in v]) for j in range(4)]==[0,0,0,1]
for root in (2,3):
    F=v[root];G=Q(-1);b=d[:]
    b[0]=Q(7)
    b[root]+=7 if root==2 else d[3]
    K=[w*(F+G*x) for w,x in zip(b,v)]
    K[0]-=sum(K)
    assert K==[w*(F+G*x) for w,x in zip(d,v)]
    B=[w-b[3]*u/d[3] for w,u in zip(b,d)]
    R=[w*x-b[3]*v[3]*u/d[3] for w,x,u in zip(b,v,d)]
    U=[w-K[3]*u/d[3] for w,u in zip(K,d)]
    assert all(U[i] for i in (1,2)) and all(U[i]==F*B[i]+G*R[i] for i in (1,2))
    if root==2:assert B[1]==0 and B[2]!=0
    else:assert B[1] and B[2] and R[1]/B[1]!=R[2]/B[2]
print('The corrected origin covector has nonzero square charge, the last-only correction, and either silent origin mask.')

def mv(T,x):return [dot(r,x) for r in T]
def mm(T,S):return [[dot(r,c) for c in zip(*S)] for r in T]
def diag(z):return [[a if i==j else Q(0) for j in range(len(z))] for i,a in enumerate(z)]
def comm(T,Z,x):
    return [a-b-c for a,b,c in zip(mv(Z,mv(T,x)),mv(T,mv(Z,x)),mv(T,mv(T,x)))]

# A tested bank containing one equal-ratio exterior duplicate and one silent origin coordinate.
z=list(map(Q,(0,3,3,1,1,2,1)));Z=diag(z)
β=list(map(Q,(1,3,-6,0,3,2,1)));R=list(map(Q,(0,5,-10,0,8,-3,2)));U=list(map(Q,(0,0,0,0,5,0,1)))
# Build a transformed T with arbitrary other entries and identically zero rows at the eliminated positions.
drop={2,3}; keep=[i for i in range(7) if i not in drop]
A=[[Q((i+2)*(j+1)%11-4,5) if j<=i and i not in drop else Q(0) for j in range(7)] for i in range(7)]
S=diag([Q(1)]*7);Si=diag([Q(1)]*7)
S[2][1]=Q(2);Si[2][1]=Q(-2)
T=mm(mm(Si,A),S)
A2=[[A[i][j] for j in keep] for i in keep]
Z2=diag([z[i] for i in keep])
assert mm(S,Z)==mm(Z,S)
for p in range(1,7):
    for x in ([w*c**p for w,c in zip(β,z)],[w*c**(p%3) for w,c in zip(R,z)],U):
        y=mv(S,x)
        assert all(y[i]==0 for i in drop) and all(mv(A,y)[i]==0 for i in drop)
        if DIRECT:
            want=mv(S,comm(T,Z,x))
        else:
            want=comm(A,Z,y)
        assert [want[i] for i in keep]==comm(A2,Z2,[y[i] for i in keep])
print('Same-clock exterior shear and omission of silent test coordinates preserve the exact triangular commutators.')
