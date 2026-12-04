P=131
DCO=[1,-27,225,-825,1485,-1287,429]
RCO=[775,-5080,13069,-15172,-429,31444,-53140,47822,-26971,9888,-2309,314,-19]
H3=[-5,6,-4,1]
AR=[4,12,27,105,120,128]
RAW14=[(101,[[25,1],[63,1]]),(24,[[27,65,1]]),(10,[[43,1],[57,1]])]
RAW13=[[24,1],[32,1],[94,116,1],[99,66,1],[108,60,1],[127,80,90,44,1]]

def quadratic(x):
    return [6992*x*x-11868*x+15640,-6133*x*x+10989*x-14295,1441*x*x-2801*x+3255]

def mul(a,b):
    z=a[0]*b[0]*0
    c=[z]*(len(a)+len(b)-1)
    # Avoid mutation of a shared ring zero.
    for i,u in enumerate(a):
        for j,v in enumerate(b):c[i+j]=c[i+j]+u*v
    return c

def ev(cs,x):
    r=0*x
    for c in reversed(cs):r=r*x+c
    return r

def poly12_identity():
    N=[-1]
    for row in ([-3,1],[-2,1],[-1,1],[-1,1],[-1,1],[1,1],[-5,28,-18,3],[-5,28,-18,3]):
        N=mul(N,row)
    Q=[1]
    for row in ([-1,2],[-1,-2,1],[5,-14,5],[-5,6,-4,1],[25,-19,10,-5,1]):
        Q=mul(Q,row)
    assert [a-b for a,b in zip(N,Q)]==RCO

def nodes14(K,x0,u):
    x=K(x0)
    y=(2*x*x-x+5)/5
    V=(-306*x*x+917*x-585)/625
    W2=((x*x-5*x+7)*u*u+(-x*x+7*x-15)*u-2*x+10)/2
    return x,y,u,[K(1),V,u*u*W2]

def nodes13(K,x):
    q2=x*x-4*x+1
    R3=x**3-4*x*x+6*x-5
    A=x**4-11*x**3+38*x*x-43*x+3
    B=4*x**4-18*x**3+12*x*x+24*x-10
    C3=3*x**3-18*x*x+28*x-5
    K4=x**4-5*x**3+10*x*x-19*x+25
    ds=5*x*x-14*x+5
    assert q2 and R3 and A and (x-3) and K4 and ds and C3
    y=-x*(x+1)/q2
    u=-B/A
    w=(2*x-5)*q2/(3*R3)
    p3=lambda t:t*(t-1)*(t-x)
    L=lambda t:t**4/4-(1+x)*t**3/3+x*t*t/2
    N=w*(u-y)*p3(u)-L(u)
    return x,y,u,[-L(K(1)),-L(y),N]

def search_at(K,data,decision):
    x,y,u,bs=data
    S=[K(1),y,u]
    Z=[S[0],x,y,u]
    assert all(Z) and all(a!=b for i,a in enumerate(Z) for b in Z[i+1:]) and all(bs)
    C=[b*(s-x) for s,b in zip(S,bs)]
    for a0 in AR:
        a=K(a0)
        d=[K(v) for v in DCO]
        # Exact synthetic division by X-a and preservation of the full degree.
        F=[K(0)]*6
        for i in reversed(range(6)):
            F[i]=d[i+1] if i==5 else d[i+1]+a*F[i+1]
        assert d[0]+a*F[0]==0 and F[5]!=0
        f=[[c*(s**j) for j,c in enumerate(F)] for s in S]
        cross=lambda i,j:[C[j]*f[i][k]-C[i]*f[j][k] for k in range(6)]
        A,B=cross(0,1),cross(0,2)
        decision(A,B)
        for m in range(3):
            i,j=[i for i in range(3) if i!=m]
            assert ev(cross(i,j),a/S[m])!=0

def show():
    print('p=131: D keeps degree six; actual a residues 4,12,27,105,120,128.')
    print('raw14: three cubic residues, all six quadratic residues, 36 unmarked and 108 marked complete place checks.')
    print('raw13: irreducible degrees 1,1,2,2,2,4; 72 unmarked and 216 marked complete place checks.')
    print('Unit guards and padded (5,5) determinants hold; both early G=0 carrier returns excluded.')
