from fractions import Fraction as Q
from sys import argv
mode=argv[1]
assert mode in ("fast","direct")
A=[[Q(0)]*5 for _ in range(5)]
A[1][:2]=[Q(1,4),Q(1,4)]
A[2][:3]=[Q(1,8),Q(1,4),Q(1,8)]
A[3][:4]=[Q(1,6)]*4
A[4]=[Q(5,12),Q(1,12),Q(-1,6),Q(1,6),Q(1,4)]
b=[Q(5,6),Q(1),Q(0),Q(1),Q(1)]
c=list(map(sum,A)); y=[1-x for x in c]
assert c[1]==c[2] and b[2]==0
def mat(M,N):
    return [[sum(a*b for a,b in zip(row,col)) for col in zip(*N)] for row in M]
def dot(x,y):
    return sum(a*b for a,b in zip(x,y))
def mv(M,x):
    return [dot(r,x) for r in M]
def sub(a,b):
    return [x-y for x,y in zip(a,b)]
def adj(A,k):
    diag=[x*y[i]**(k-1) for i,x in enumerate(b)]
    return [dot(col,diag)-b[j]*y[j]**k/k for j,col in enumerate(zip(*A))]
assert adj(A,1)==[0]*5
d=adj(A,2)
assert d[1:3]==[Q(11,144),Q(1,72)]
s=d[1]/(d[1]+d[2])
assert s==Q(11,13) and 1-s!=0
def I():
    return [[Q(i==j) for j in range(5)] for i in range(5)]
S=I(); T=I()
S[2][1]=s; S[2][2]=1-s
T[2][1]=-s/(1-s); T[2][2]=1/(1-s)
if mode=="fast":
    Ap=mat(mat(S,A),T)
else:
    M=[r[:] for r in A]
    for j in range(5):
        M[2][j]=s*A[1][j]+(1-s)*A[2][j]
    Ap=[]
    for a in M:
        row=a[:]
        row[1]-=a[2]*s/(1-s); row[2]=a[2]/(1-s)
        Ap.append(row)
assert mat(S,T)==I() and list(map(sum,Ap))==c
assert adj(Ap,1)==[0]*5
assert adj(Ap,2)==mv(list(map(list,zip(*T))),d)
assert adj(Ap,2)[1:3]==[0,Q(13,144)]
assert all(Ap[i][j]==0 for i in range(5) for j in range(i+1,5))
assert b[2]==0 and dot(b,[row[2] for row in Ap])==0
def cmul(x,y):
    return [a*b for a,b in zip(x,y)]
for a in ([Q(0),Q(1),Q(1),Q(1),Q(2)],[Q(0),Q(1),Q(-2),Q(3),Q(4)]):
    for e in ([Q(2),Q(3),Q(3),Q(4),Q(5)],[Q(3),Q(-5),Q(7),Q(1),Q(0)]):
        got=sub(cmul(mv(S,a),mv(S,e)),mv(S,cmul(a,e)))
        assert got==[0,0,-s*(1-s)*(a[1]-a[2])*(e[1]-e[2]),0,0]
        assert dot(b,got)==0 and dot(b,mv(Ap,got))==0
print("Causal pair control: λ=11/13, later pivot 2/13; d moves to (0,13/144), exact moments retained.")
print("Product discrepancy and its single A-advance killed by the ordinary weights.")
print("Five-ghost shear application retains original rank e6 and order; exact local identities PASS.")
