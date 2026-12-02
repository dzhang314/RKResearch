"""Literal rational F10: actual new contact and degree-six decoder."""
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
from os import environ
import json
import sys

P=Path(__file__).resolve().parent
R=Path(environ.get("RK_RESEARCH_DIR",P.parent))
OLD=R/"erk12-f9-two-independent-sixth-means"/"literal.json"
Z,O=Q(0),Q(1)
z=Q(3,2)
def pad(p,n):return p+[Z]*(n-len(p))
def ev(p,x):
    a=Z
    for v in reversed(p):a=a*x+v
    return a
def ip(p):return [Z]+[v/(i+1)for i,v in enumerate(p)]
def dp(p):return [i*p[i]for i in range(1,len(p))]
def pmul(a,b):
    p=[Z]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            p[i+j]+=x*y
    return p
def dot(a,b):return sum((x*y for x,y in zip(a,b,strict=True)),Z)
def rank(M):
    A=[r[:]for r in M];i=0
    for j in range(len(A[0])):
        k=next((k for k in range(i,len(A))if A[k][j]),None)
        if k is None:continue
        A[k],A[i]=A[i],A[k]
        u=A[i][j]
        for l in range(i+1,len(A)):
            v=A[l][j]/u
            if v:A[l]=[a-v*b for a,b in zip(A[l],A[i],strict=True)]
        i+=1
        if i==len(A):break
    return i
K=[Z,Q(2),Q(-3),O]
J=pmul(pmul(K,K),[-z,O])
U=dp(J);uz=ev(U,z)
assert uz==Q(9,64)
def projection(p):
    c=ev(p,z)/uz
    n=max(len(p),len(U))
    return [a-c*b for a,b in zip(pad(p,n),pad(U,n),strict=True)]
def make():
    raw=OLD.read_bytes()
    assert sha256(raw).hexdigest()=="92b72bfeb31eb31a0376d543f5d0a65702dc560723d823b5481a62f542f43ab7"
    old=json.loads(raw)
    A=[[2*Q(v) for v in row]for row in old["A"]]
    D=[[Q(v)/2**j for v in row]for j,row in enumerate(old["D"])]
    cols=list(zip(*D,strict=True))
    A.append([ev(ip(col),z)for col in cols])
    D=[projection(list(col))for col in cols]+[[u/uz for u in U]]
    return A,[list(row)for row in zip(*D,strict=True)]
def pack(A,D):
    return json.dumps({"A":[list(map(str,row))for row in A],
       "D":[list(map(str,row))for row in D]},separators=(",",":"))+"\n"
if __name__=="__main__":
    A,D=make();out=pack(A,D)
    if "--emit" in sys.argv:(P/"literal.json").write_text(out)
    else:assert out==(P/"literal.json").read_text()
    print("Exact rational 10 genuine strict rows, with four literal primitive and evaluation contacts")
