"""Common independent receipt-decoding and tree checks for factorial RK certificates."""
from fractions import Fraction as Q
from math import gcd, prod

if not __debug__:
    raise RuntimeError("Run the receipt verifier with assertions enabled")


def receipt_readers(order, payment):
    """Return the original denominator, vector and matrix readers at a fixed grade."""
    def denominator(d, p):
        assert p==order
        q = int(d["den"])
        power, factor = d["pay_exp"], int(d["pay_cofactor"])
        assert q>0 and factor>0 and 0<=power<=64
        assert q*factor == payment**power
        return q


    def read_vec(obj, n, p):
        q = denominator(obj, p)
        assert len(obj["num"]) == n
        return [Q(int(x),q) for x in obj["num"]]


    def read_mat(obj, m, n, p):
        q = denominator(obj, p)
        assert len(obj["num"]) == m and all(len(row)==n for row in obj["num"])
        return [[Q(int(x),q) for x in row] for row in obj["num"]]
    return denominator, read_vec, read_mat


def dot(u,v):
    if len(u)!=len(v):
        raise ValueError("different dot lengths")
    return sum((u[i]*v[i] for i in range(len(u))),0)


def tpose(a):
    return [list(col) for col in zip(*a,strict=True)]


def act(a,v):
    return [dot(row,v) for row in a]


def compose(a,b):
    return [act(tpose(b),row) for row in a]


def allzero(xs):
    return all(x==0 for x in xs)


def integers(rows,n):
    assert all(len(row)==n for row in rows)
    return [[int(x) for x in row] for row in rows]


def coordinates(columns, coords, dim):
    assert columns and len(coords)==len(columns)
    assert all(len(c)==dim for c in columns)
    return [sum(q*c[i] for q,c in zip(coords,columns,strict=True)) for i in range(dim)]


def shape(t):
    branches = [shape(u) for u in t]
    size = 1+sum(n for n,_ in branches)
    return size, size*prod(q for _,q in branches)


def phi(A, t):
    child_values = [act(A,phi(A,u)) for u in t]
    return [prod(c[i] for c in child_values) for i in range(len(A))]


def paid_remainder(n, base):
    n=abs(n)
    assert n>0
    while (g:=gcd(base,n))!=1:
        n//=g
    return n


def cardinal_mass(a,grid):
    p,den=[Q(1)],Q(1)
    for x in grid:
        if x==a:
            continue
        den*=a-x
        q=[Q(0)]*(len(p)+1)
        for j,z in enumerate(p):
            q[j]-=x*z
            q[j+1]+=z
        p=q
    return sum((v/(j+1) for j,v in enumerate(p) if j%2==0),Q(0))/den


def word(prefix):
    t=[]
    for letter in reversed(prefix):
        t=[t] if letter=="A" else t+[[]]
    return t
