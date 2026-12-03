"""Small field-generic polynomial and determinant routines, coefficients ascending."""
def val(p,x):
    v=x*0
    for z in reversed(p):v=x*v+z
    return v
def poly(roots,one):
    p=[one]
    for x in roots:p=mul(p,[-x,one])
    return p
def mul(a,b):
    c=[a[0]*0 for _ in range(len(a)+len(b)-1)]
    for i,x in enumerate(a):
        for j,y in enumerate(b): c[i+j]+=x*y
    return c
def add(a,b):
    z=a[0]*0
    return [(a[i] if i<len(a) else z)+(b[i] if i<len(b) else z) for i in range(max(len(a),len(b)))]
def sc(a,c):return [x*c for x in a]
def primitive(a):return [a[0]*0]+[x/(i+1)for i,x in enumerate(a)]
def I(p,x):return val(primitive(p),x)
def derivative(p):return [i*x for i,x in enumerate(p) if i]
def det2(a,b):return a[0]*b[1]-a[1]*b[0]
def det3(M):
    return sum(M[0][i]*(M[1][(i+1)%3]*M[2][(i+2)%3]-M[1][(i+2)%3]*M[2][(i+1)%3])for i in range(3))
def solve3(M,b):
    q=det3(M);id=range(3)
    return [det3([[b[i]if j==k else M[i][j] for j in id]for i in id])/q for k in id]
def dot(a,b):return sum(x*y for x,y in zip(a,b,strict=True))

