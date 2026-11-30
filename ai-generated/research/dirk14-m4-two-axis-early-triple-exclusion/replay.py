"""Exact coefficient check of the local three-amplitude row."""
from itertools import product

def mul(a,b):
    out={}
    for x,m in a.items():
        for y,n in b.items():
            z=tuple(i+j for i,j in zip(x,y))
            out[z]=out.get(z,0)+m*n
    return {k:v for k,v in out.items() if v}

def add(*a):
    out={}
    for p in a:
        for x,c in p.items():out[x]=out.get(x,0)+c
    return {k:v for k,v in out.items() if v}

def neg(p):
    return {a:-c for a,c in p.items()}

a,b,c={(1,0,0):1},{(0,1,0):1},{(0,0,1):1}
r,s,t=add(b,neg(c)),add(c,neg(a)),add(a,neg(b))
assert add(r,s,t)=={}
assert add(mul(r,a),mul(s,b),mul(t,c))=={}
assert add(mul(r,mul(a,a)),mul(s,mul(b,b)),mul(t,mul(c,c)))==mul(mul(t,add(a,neg(c))),r)
for x,y,z in product(range(-4,5),repeat=3):
    if len({x,y,z})==3:
        assert (y-z)*x*x+(z-x)*y*y+(x-y)*z*z
print("exact degree-two local amplitude determinant: OK")
