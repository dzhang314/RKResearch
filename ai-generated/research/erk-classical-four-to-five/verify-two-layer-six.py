"""Exact two-layer extension of the six-stage Dormand–Prince head.
Rational arithmetic, independent unordered recursive tree generator.
"""
from fractions import Fraction as Q
from functools import lru_cache
from math import prod

H = [[],[Q(1,5)],[Q(3,40),Q(9,40)],[Q(44,45),Q(-56,15),Q(32,9)],
     [Q(-113,144),Q(85,24),Q(-22,9),Q(3,16)],
     [Q(-559,144),Q(205,12),Q(-259,18),Q(49,48),Q(7,6)]]
OLD = [Q(7,72),0,Q(25,63),Q(25,72),Q(1,9),Q(1,21)]
HEAD = [r+[0]*(6-len(r)) for r in H]

def dot(a,b):
    return sum(u*v for u,v in zip(a,b,strict=True))

def graft_leaf(t):
    yield tuple(sorted(t+((),)))
    for i,u in enumerate(t):
        for v in graft_leaf(u):
            yield tuple(sorted(t[:i]+(v,)+t[i+1:]))

T=[None,[()]]
for n in range(2,7):
    T.append(sorted({v for t in T[-1] for v in graft_leaf(t)}))
assert list(map(len,T[1:])) == [1,1,2,4,9,20]

@lru_cache(None)
def tree_data(t):
    s,d=1,1
    for u in t:
        n,f=tree_data(u)
        s,d=s+n,d*f
    return s,s*d

def stage_weights(A):
    @lru_cache(None)
    def v(t):
        columns=[v(u) for u in t]
        return tuple(prod(dot(row,col) for col in columns) for row in A)
    return v

def eliminate(rows,n):
    a=[list(map(Q,row)) for row in rows]
    r=0
    piv=[]
    for j in range(n):
        p=next((i for i in range(r,len(a)) if a[i][j]),None)
        if p is None: continue
        a[r],a[p]=a[p],a[r]
        z=a[r][j]
        a[r]=[v/z for v in a[r]]
        for i in range(len(a)):
            if i!=r and a[i][j]:
                z=a[i][j]
                a[i]=[x-z*y for x,y in zip(a[i],a[r])]
        piv.append(j)
        r+=1
    return a,piv

def rows_through(A,n):
    v=stage_weights(A)
    return [v(t) for shapes in T[1:n+1] for t in shapes], [tree_data(t) for shapes in T[1:n+1] for t in shapes]

def moment_row(A,n,x):
    cols, data=rows_through(A,n)
    x=Q(x)
    a,piv=eliminate([list(v)+[x**k/f] for v,(k,f) in zip(cols,data)],len(A))
    assert all(not row[-1] for row in a[len(piv):])
    u=[Q(0)]*len(A)
    for j,row in zip(piv,a):
        u[j]=row[-1]
    for v,(k,f) in zip(cols,data,strict=True):
        assert dot(u,v)==x**k/f
    return u

# Literal head order five, its degree-three decoder and its grade-four alias dimension.
v_head=stage_weights(HEAD)
for t in [t for shapes in T[1:6] for t in shapes]:
    assert dot(OLD,v_head(t))==Q(1,tree_data(t)[1])
tall=()
for _ in range(5):
    tall=(tall,)
assert dot(OLD,v_head(tall))==Q(1,600)
for n,expect in [(4,6),(5,9)]:
    cols, data=rows_through(HEAD,n)
    rank0=len(eliminate(cols,6)[1])
    rank1=len(eliminate([list(v)+[Q(k,f) if j==k-1 else Q(0) for j in range(n)]
                         for v,(k,f) in zip(cols,data)],6+n)[1])
    assert (rank0,rank1)==(6,expect)

# Three first-layer rows, including an earlier genuine endpoint stage.
stage1=[moment_row(HEAD,4,x) for x in (1,Q(1,3),Q(2,3))]
assert stage1[0]==OLD
A9=[r+[0]*3 for r in HEAD+stage1]
assert len(eliminate(rows_through(A9,5)[0],9)[1])==9

# Three second-layer rows: Boole's other two nodes already occur at stages 1 and 7.
stage2=[moment_row(A9,5,x) for x in (Q(1,4),Q(1,2),Q(3,4))]
A=[r+[0]*3 for r in A9+stage2]
B=[Q(7,90),0,0,0,0,0,Q(7,90),0,0,Q(32,90),Q(12,90),Q(32,90)]
assert [sum(r) for r in A]==[0,Q(1,5),Q(3,10),Q(4,5),Q(1,2),1,1,
                             Q(1,3),Q(2,3),Q(1,4),Q(1,2),Q(3,4)]
assert all(not any(row[i:]) for i,row in enumerate(A))
assert all(not any(row[6:]) for row in A[6:9])
assert all(not any(row[9:]) for row in A[9:])
assert any(any(row[6:9]) for row in A[9:])
v=stage_weights(A)
for t in [t for shapes in T[1:7] for t in shapes]:
    assert dot(B,v(t))==Q(1,tree_data(t)[1]),t
assert 7*dot(B,v(((),)*6))-1==Q(1,384)

# Formal centered Lobatto moments for an eleven-stage extension over Q(sqrt(5)).
for k in range(3):
    assert Q(1,6)+Q(5,6*5**k)==Q(1,2*k+1)
assert 7*(Q(1,6)+Q(5,6*5**3)-Q(1,7))/64==Q(1,300)
print("Dormand–Prince head: order 5; actual/joint ranks 6/6, then 6/9.")
print("12-stage rational two-layer extension: all 37 rooted conditions; cleared bush-seven defect 1/384.")
print("Lobatto centered moments: precision 5; cleared bush-seven defect 1/300.")

def two_physical_rows():
    def right(row,A):
        return [dot(row,col) for col in zip(*A)]

    v=stage_weights(HEAD)
    one=list(v(()))
    c=list(v(((),)))
    d=list(v((((),),)))
    g=[d_i-Q(1,2)*c_i*c_i for d_i,c_i in zip(d,c)]
    k=[dot(row,g) for row in HEAD]
    cols=[one,c,[a*a for a in c],[a**3 for a in c],g,k]

    def read(values):
        a,piv=eliminate([col+[z] for col,z in zip(cols,values,strict=True)],6)
        assert len(piv)==6
        out=[row[-1] for row in a]
        assert [dot(out,col) for col in cols]==values
        return out

    L1=right(OLD,HEAD)
    L2=read([Q(1,6),Q(1,24),Q(1,60),Q(1,120),0,0])
    assert L1==[b*(1-x) for b,x in zip(OLD,c)]
    correction=[a-b for a,b in zip(L2,right(L1,HEAD))]
    for t in [t for shapes in T[1:5] for t in shapes]:
        n,f=tree_data(t)
        assert dot(L2,v(t))==Q(1,(n+1)*(n+2)*f)

    def lift(z,rho,j):
        sigma=read([1,z,z*z,z**3,0,j])
        s=[a+b/rho for a,b in zip(right(sigma,HEAD),correction)]
        R=[a-rho*b for a,b in zip(L1,sigma)]+[rho]
        V=stage_weights([row+[0] for row in HEAD+[s]])
        assert sum(s)==z and dot(s,c)==z*z/2
        assert all(q==0 or w==0 for q,w in zip(g,sigma))
        for t in [t for shapes in T[1:6] for t in shapes]:
            n,f=tree_data(t)
            actual=V(t)
            if n<=4:
                assert dot(sigma,v(t))==actual[-1]
            assert dot(R,actual)==Q(1,(n+1)*f)
        return s,sigma,R

    x,y=Q(1,4),Q(2,3)
    u,w=Q(304,675),Q(567,4400)
    sx,X,Rx=lift(x,u,Q(83,7296))
    sy,Y,Ry=lift(y,w,Q(-106,1701))
    b7,b8=u/(y-x),-w/(y-x)
    tap=u/b8
    A8=[row+[0,0] for row in HEAD]+[sx+[0,0],[a-tap*b for a,b in zip(sy,X)]+[tap,0]]
    beta=[a-b7*b-b8*c0 for a,b,c0 in zip(OLD,X,Y)]+[b7,b8]
    assert beta==[Q(13,225),0,Q(-695,693),Q(5,12),Q(53,75),Q(79,1575),Q(1216,1125),Q(-1701,5500)]
    assert all(not any(row[i:]) for i,row in enumerate(A8))
    assert [sum(row) for row in A8]==c+[x,y]
    assert right(beta,A8)==Rx+[0] and beta[7]*A8[7][6]==u

    V=stage_weights(A8)
    for t in [t for shapes in T[1:7] for t in shapes]:
        assert dot(beta,V(t))==Q(1,tree_data(t)[1]),t
    assert 7*dot(beta,V(((),)*6))-1==Q(-41,120000)
    print("Eight-stage rational two-row extension: two 17-condition Beta lifts; all 37 ordinary order-six conditions.")
    print("Cleared unpaid bush-seven defect -41/120000.")

two_physical_rows()
