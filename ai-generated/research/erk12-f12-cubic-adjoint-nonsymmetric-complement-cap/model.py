"""Field-generic original old equations and reverse-band remainder, for any Jacobi pair."""
def val(p,x):
    t=x*0
    for v in reversed(p):t=t*x+v
    return t
def add(a,b):
    if not a:return b[:]
    if not b:return a[:]
    z=a[0]*0
    return [(a[i]if i<len(a)else z)+(b[i]if i<len(b)else z)for i in range(max(len(a),len(b)))]
def sc(a,b):return [b*x for x in a]
def mul(a,b):
    c=[a[0]*0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):c[i+j]+=x*y
    return c
def ints(p,x):
    return val([x*0]+[v/(i+1)for i,v in enumerate(p)],x)
def div(a,b):
    z=a[0]*0
    c=[z]*(len(a)-len(b)+1)
    a=a[:]
    while len(a)>=len(b):
        i=len(a)-len(b)
        c[i]=a[-1]/b[-1]
        for j,u in enumerate(b):a[i+j]-=u*c[i]
        a.pop()
    return c,a
def det2(a,b):return a[0]*b[1]-a[1]*b[0]
def det3(M):return sum(M[0][i]*(M[1][(i+1)%3]*M[2][(i+2)%3]-M[1][(i+2)%3]*M[2][(i+1)%3])for i in range(3))
def solve(M,v):
    n=len(M)
    det=det3 if n==3 else lambda X:det2(*X)
    d=det(M)
    assert d!=0,(M,v)
    return [det([[v[i]if j==k else M[i][j]for j in range(n)]for i in range(n)])/d for k in range(n)],d
def setup(a,b):
    O=a*0+1;Z=a*0;T=[O,-O]
    J5=[O*n/d for n,d in ((-1,132),(5,33),(-10,11),(25,11),(-5,2),(1,1))]
    P2=mul([-a,O],[-b,O]);Q3,R=div(J5,P2)
    assert all(v==Z for v in R)
    E=mul(T,Q3);IX=[ints(E,O)]+[-v/(i+1)for i,v in enumerate(E)]
    P,r=div(IX,T)
    assert all(v==Z for v in r)
    _,Z2=div(P,Q3)
    assert any(v!=Z for v in Z2)
    return O,Z,T,P2,Q3,Z2,R
def regular(a,b):
    O,Z,T,P2,Q3,Z2,_=setup(a,b)
    V=[Z]+P2
    F=[[ints([Z]*j+V,c)for j in range(3)]for c in (a,b)]
    vx,d=solve([row[:2]for row in F],[-row[-1]for row in F])
    S2=vx+[O]
    assert all(ints(mul(V,S2),v)==0 for v in (a,b))
    U=mul(T,mul(Z2,mul(V,S2)))
    c0=ints([Z]+U,O);c1=-ints(U,O)
    return S2,d,c0,c1
def singular(h,b):
    O,Z,T,P2,Q3,Z2,_=setup(h,b)
    V=[Z]+[-b,O]
    U=mul(T,mul(Z2,mul(V,[-h,O])))
    F=[[ints([Z]*j+V,c)for j in range(4)]for c in (h,b)]
    F.append([ints([Z]*j+U,O)for j in range(4)])
    vx,d=solve([row[:3]for row in F],[-row[-1]for row in F])
    S3=vx+[O]
    assert all(ints(mul(V,S3),v)==0 for v in (h,b)) and ints(mul(U,S3),O)==0
    return S3,d,ints([Z]+S3,b)
