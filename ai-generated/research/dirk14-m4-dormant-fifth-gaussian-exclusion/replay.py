"""Exact rational Gaussian/terminal sixth-contact replay, no dependencies."""
from fractions import Fraction as F
from math import prod

D=[1,-27,225,-825,1485,-1287,429]
V=[F(-4,35),F(6,7),F(-12,7),F(1)]
I=[F(9,84),F(-44,84),F(1,2)]
A=[F(14,220500),F(-15,220500)]
B=[F(-26,1543500),F(195,1543500),F(-180,1543500)]
X=F(13,15)
SR = [55325,-1278225,9140625,-28796625,44562375,-33211035,9519939]

def trim(p):
    q=list(p)
    while q and not q[-1]:
        q.pop()
    return q

def add(a,b):
    r=[F(0)]*max(len(a),len(b))
    for i,c in enumerate(a):r[i]+=c
    for i,c in enumerate(b):r[i]+=c
    return trim(r)

def mul(a,b):
    if not a or not b:
        return []
    r=[F(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            r[i+j]+=x*y
    return trim(r)

def product(*a):
    r=[F(1)]
    for s in a:
        r=mul(r,s if isinstance(s,list) else [s])
    return r

def div(a,b):
    a=trim(a);q=[F(0)]*max(0,len(a)-len(b)+1)
    while len(a)>=len(b):
        i=len(a)-len(b); z=F(a[-1],b[-1]); q[i]=z
        a=add(a,[F(0)]*i+product(-z,b))
    return trim(q),a

def gcd(a,b):
    while b:
        a,b=b,div(a,b)[1]
    return [F(x,a[-1]) for x in a]

def ev(a,x):
    y=F(0)
    for z in a[::-1]:
        y=y*x+z
    return y

def J(a,j):
    return [F(0)]*(j+1)+[F(c,i+j+1) for i,c in enumerate(a)]

def test():
    # Cubic monic orthogonality for the weight x on [0,1].
    assert all(sum(v/F(i+q+2) for i,v in enumerate(V))==0 for q in range(3))
    assert I==[F(1,4)+V[2]/3+V[1]/2, F(1,3)+V[2]/2,F(1,2)]
    v4=mul(V,[-1,1]);u1,u2=J(v4,1),J(v4,2)
    assert div(mul(I,u1[1:]),V)[1]==A
    assert div(mul(I,u2[1:]),V)[1]==B
    W=product([0,0,1],[-1,1],[-1,1])
    assert u1==product(F(1,210),W,[-2,5],[-6,7])
    assert u2==product(F(1,210),W,[0,1],[8,-35,30])
    assert gcd(u1,u2)==W
    assert add(mul(B,u1),product(-1,A,u2))==product(F(-1,1543500),W,[-13,15],V)
    assert ev(A,1)==F(-1,220500)
    w=ev(u1,X)/(X*ev(A,X))
    assert w==F(5096,2025)
    # Clear the displayed sixth terminal residual, coefficient of each t^j.
    K=[]
    for j,d in enumerate(D):
        P=[F(0)]*j+[F(d)]
        R=div(mul(P,I),V)[1]
        K.append(X*ev(A,X)*ev(P,X)-ev(u1,X)*ev(R,X))
    assert K==[F(2483*c,37674492187500) for c in SR]
    assert gcd(K,list(map(F,D)))==[1]
    for p,receipt in [(1237,974),(1361,782)]:
        roots=[i for i in range(p) if int(ev(D,i))%p==0]
        vs=[2483*int(ev(SR,r))%p for r in roots]
        assert len(roots)==6 and all(vs) and prod(vs)%p==receipt
        print("split",p,"all six terminal residuals",vs,"product",receipt)
    print("rational cubic Gaussian, two primitive quotients, forced sixth and exact gcd: OK")

if __name__=="__main__":
    test()
