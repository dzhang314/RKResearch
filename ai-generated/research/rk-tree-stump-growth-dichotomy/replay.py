from contextlib import redirect_stdout
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path
from random import Random
import io, runpy

# Reuse the exact tree and sampling infrastructure without changing the
# historical checksummed packet.
with redirect_stdout(io.StringIO()):
    prev=runpy.run_path(str(Path(__file__).resolve().parent.parent/
                           "rk-tree-stump-finite-algebra-lift/replay.py"))
trees=prev["trees"]; mv=prev["mv"]; mm=prev["mm"]
Algebra=prev["Algebra"]; split_product=prev["split_product"]
nonsplit_product=prev["nonsplit_product"]; nonsplit_curves=prev["nonsplit_curves"]
split_curves=prev["split_curves"]

count=0
for q in (2,3,5,7,11,13):
    # v^2 = a + b v in a quadratic extension, or v^2=0 in dual numbers.
    a,b=(1,1) if q==2 else (next(x for x in range(1,q) if all(y*y%q!=x for y in range(q))),0)
    for aa,bb in ((0,0),(a,b)):
        def mul(u,v):
            return ((u[0]*v[0]+aa*u[1]*v[1])%q,
                    (u[0]*v[1]+u[1]*v[0]+bb*u[1]*v[1])%q)
        for k in range(q+1):
            for nodes in combinations(range(q),k):
                val=(1,0)
                for x in nodes: val=mul(val,(-x,1))
                assert val!=(0,0)
                for x in nodes:
                    z=1
                    for y in nodes:z=z*(x-y)%q
                    assert z==0
                count+=1
        v=(1,0)
        for _ in range(q): v=mul(v,(0,1))
        assert v!=(0,1)
print(f"Squarefree annihilator: {count} exact node-subset cases over six prime fields.")

def diag(v):
    return [[x if i==j else 0 for j in range(len(v))] for i,x in enumerate(v)]
def sub(A,B):
    return [[x-y for x,y in zip(r,s)] for r,s in zip(A,B)]
def comm(A,B):return sub(mm(A,B),mm(B,A))
def eye(n):return diag([1]*n)

r=Random(313)
tests=0
for n in range(1,11):
    for _ in range(15):
        A=[[r.randrange(-3,4) if j<=i else 0 for j in range(n)] for i in range(n)]
        P=eye(n)
        for _ in range(n):
            X,Y=diag([r.randrange(-3,4) for _ in range(n)]),diag([r.randrange(-3,4) for _ in range(n)])
            T=mm(X,comm(A,Y))
            assert all(T[i][j]==0 for i in range(n) for j in range(i,n))
            P=mm(T,P)
        assert not any(x for row in P for x in row)
        tests+=1
        gamma=r.randrange(1,5); A1=sub(A,diag([A[i][i]-gamma for i in range(n)]))
        P=eye(n)
        for _ in range(n):
            T=mm(diag([r.randrange(-3,4) for _ in range(n)]),sub(A1,diag([gamma]*n)))
            P=mm(T,P)
        assert not any(x for row in P for x in row)
        tests+=1
for d in range(2,11):
    D=[[0]*d for _ in range(d)]
    for j in range(d):D[(j+1)%d][j]=j+2
    v=[1]+[0]*(d-1)
    for j in range(2*d+1):
        a,b=j%d,(j+1)%d
        M,N=diag([int(i==a) for i in range(d)]),diag([int(i==b) for i in range(d)])
        v=mv(mm(N,comm(D,M)),v)
        assert v[b] and sum(x!=0 for x in v)==1
        tests+=1
print(f"Triangular commutator and diagonal products: {tests} exact checks.")

def weights(A,b,T,red):
    out={}; result={}
    for t in T:
        factors=[mv(A,out[u]) for u in t]
        v=[red(1)]*len(A)
        for f in factors:v=[red(x*y) for x,y in zip(v,f)]
        out[t]=v
        result[t]=red(sum(x*y for x,y in zip(b,v)))
    return result

def split_layers(D,b,p,gamma,red):
    d=len(D);s=d*p
    A=[[red(0)]*s for _ in range(s)]
    for i in range(s): A[i][i]=red(gamma)
    for k in range(1,p):
        for i in range(d):
            for j in range(d):
                A[k*d+i][(k-1)*d+j]=red(D[i][j]-gamma*(i==j))
    return A,[red(0)]*(s-d)+b

checks=0
for q in (0,2,3,5,7):
    red=(lambda x:x%q) if q else Q
    for d in (2,3,4):
        D=[[red(r.randrange(-3,4)) for _ in range(d)] for _ in range(d)]
        b=[red(r.randrange(-3,4)) for _ in range(d)]
        for p in range(2,8):
            T,_=trees(p); exact=weights(D,b,T,red)
            for gamma in (0,1):
                A,b1=split_layers(D,b,p,gamma,red)
                assert all(A[i][i]==red(gamma) and not any(A[i][j] for j in range(i+1,len(A))) for i in range(len(A)))
                assert weights(A,b1,T,red)==exact
                checks+=len(T)
print(f"Split ERK and strict SDIRK layers: {checks} rooted-tree equalities over Q and four prime fields.")

checks=0
for B,sampler in ((Algebra(4,split_product),split_curves),(Algebra(6,nonsplit_product),nonsplit_curves)):
    d=B.d
    D=[[Q(((i+2)*(j+3)+i*j*j)%11-5,3) for j in range(d)] for i in range(d)]
    lam=[Q((-1)**i*(i+1),2) for i in range(d)]
    for p in range(2,6):
        T,_=trees(p); direct={}; expected={}
        for t in T:
            v=B.one
            for u in t:v=B.mul(v,mv(D,direct[u]))
            direct[t]=v
            expected[t]=sum(x*y for x,y in zip(lam,v))
        for gamma in (Q(1,3),Q(-2)):
            shifted=sub(D,diag([gamma]*d))
            layers=[sampler(B,q) for q in range(p)]
            sizes=[len(X) for X,E in layers];s=sum(sizes)
            A=diag([gamma]*s);start=0
            for q,(X,E) in enumerate(layers):
                if q:
                    old=start-sizes[q-1]
                    chunk=mm(mm([[Q(1)]+row for row in X],shifted),layers[q-1][1])
                    for i,row in enumerate(chunk):A[start+i][old:start]=row
                start+=sizes[q]
            b=[Q(0)]*(s-sizes[-1])+mm([lam],layers[-1][1])[0]
            assert all(A[i][i]==gamma and not any(A[i][j] for j in range(i+1,s)) for i in range(s))
            assert weights(A,b,T,Q)==expected
            checks+=len(T)
print(f"Nonsplit strict SDIRK lifts: {checks} rooted-tree equalities at prescribed nonzero diagonals.")
