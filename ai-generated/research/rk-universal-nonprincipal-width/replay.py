"""Exact replay in Z[sqrt(-5)], including diagonal translations."""
from itertools import product
O=(0,0); I=(1,0); TWO=(2,0); ALPHA=(0,1)
def add(x,y): return x[0]+y[0],x[1]+y[1]
def neg(x): return -x[0],-x[1]
def sub(x,y): return add(x,neg(y))
def mul(x,y): return x[0]*y[0]-5*x[1]*y[1],x[0]*y[1]+x[1]*y[0]
def sm(xs):
    out=O
    for x in xs:out=add(out,x)
    return out
def dot(a,b):return sm(mul(x,y) for x,y in zip(a,b))
def read(A,b):
    c=list(map(sm,A))
    ac=[dot(row,c) for row in A]
    return dot(b,[I]*5),dot(b,c),dot(b,ac),dot(b,[mul(x,x) for x in c])
def construct(T,M,L,B,g):
    # Shift the target back to the explicit chart.
    C=sub(M,mul(g,T))
    shift=add(mul(TWO,mul(g,C)),mul(mul(g,g),T))
    L0=sub(L,shift); B0=sub(B,shift)
    r,i=sub(B0,C)
    assert (r-5*i)%2==0
    a=((r-5*i)//2,0);b=(-i,0)
    w2=sub(sub(C,mul(a,TWO)),mul(b,ALPHA))
    weights=[sub(T,sm([w2,L0,a,b])),w2,L0,a,b]
    A=[[O]*5 for _ in range(5)]
    A[1][0]=I
    A[2][0]=neg(I);A[2][1]=I
    A[3][0]=TWO;A[4][0]=ALPHA
    for i in range(5):A[i][i]=g
    return A,weights
# Check targets with both real and imaginary parts, no floating point.
count=0
for g in (O,I,ALPHA):
    for r,i,a,b in product(range(-2,3),repeat=4):
        T=(r,i);M=(a,b);L=(i-a,r+b)
        D=add(mul(TWO,(a,r)),mul((-5,-1),(i,b)))
        B=add(M,D)
        A,w=construct(T,M,L,B,g)
        assert read(A,w)==(T,M,L,B)
        count+=1
print(f'{count} exact target reconstructions at three prescribed diagonals')
assert mul((-5,-1),(-5,1))==(30,0)
assert add((14,0),(-15,0))==(-1,0)
print('local generator identity and coprimality check passed')
