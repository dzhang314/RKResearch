"""Stdlib replay at p=193. No FLINT, symbolic resultant or imported packet.
Interpolate nominal Sylvester determinants from numerical physical-head probes.
With --vectors also print the four coefficient lists in the Lean receipt.
"""
from hashlib import sha256
from sys import argv

p = 193
def inv(n): return pow(n % p,-1,p)
def trim(a):
    a = [v%p for v in a]
    while a and a[-1]==0: a.pop()
    return a
def add(a,b):
    return trim([(a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0) for i in range(max(len(a),len(b)))])
def scale(a,c): return trim([c*i for i in a])
def mul(a,b):
    c=[0]*(len(a)+len(b))
    for i,v in enumerate(a):
        for j,w in enumerate(b): c[i+j]+=v*w
    return trim(c)
def divmodp(a,b):
    a=trim(a);b=trim(b);q=[]
    while len(a)>=len(b):
        z=[0]*(len(a)-len(b))+[a[-1]*inv(b[-1])%p]
        q=add(q,z);a=add(a,scale(mul(z,b),-1))
    return q,a
def at(a,x):
    v=0
    for c in reversed(a): v=(v*x+c)%p
    return v
def interp(xs,ys):
    acc=[];base=[1]
    for x,y in zip(xs,ys):
        acc=add(acc,scale(base,(y-at(acc,x))*inv(at(base,x))))
        base=mul(base,[-x,1])
    return acc
def det(mat):
    a=[list(row) for row in mat];n=len(a);d=1
    for i in range(n):
        j=next((j for j in range(i,n) if a[j][i]%p),None)
        if j is None:return 0
        if j!=i:a[i],a[j]=a[j],a[i];d=-d
        d=d*a[i][i]%p
        for j in range(i+1,n):
            q=a[j][i]*inv(a[i][i])%p
            for k in range(i+1,n):a[j][k]=(a[j][k]-q*a[i][k])%p
    return d
def syl(a,b,n,m):
    # Fixed nominal degrees, also when a sample loses a leading coefficient.
    a=(a+[0]*(n+1-len(a)))[::-1]; b=(b+[0]*(m+1-len(b)))[::-1]
    return det([[0]*i+a+[0]*(m-1-i) for i in range(m)]+[[0]*i+b+[0]*(n-1-i) for i in range(n)])
def egcd(a,b):
    r0,r1=a,b;s0,s1=[1],[];t0,t1=[],[1]
    while r1:
        q,r=divmodp(r0,r1)
        r0,r1=r1,r;s0,s1=s1,add(s0,scale(mul(q,s1),-1));t0,t1=t1,add(t0,scale(mul(q,t1),-1))
    r=inv(r0[-1])
    return scale(r0,r),scale(s0,r),scale(t0,r)


def sample(g):
    u=88; k=1+2*u-u*u;x=1-g;c=x-g*u
    B=[2,-4,1]
    H0=scale([6,-18,9,-1],inv(8))
    l4=[inv(70),-2*inv(7),9*inv(7),-2,1]
    ell=[a*pow(g,i,p)%p for i,a in enumerate(l4)]
    _,L=divmodp(mul([-6,2],ell),B)
    D,rem=divmodp(add(ell,scale(mul(L,H0),-1)),B)
    assert not rem
    D=D+[0]*(3-len(D))
    # Identity at the actual signed star positions is used only polynomially.
    def vals(s):
        y=(3*s-1)*inv(2)%p
        E3=mul(B,[-s,1])
        head=add(H0,scale(E3,inv(8)))
        assert len(head)<=3
        tap=sum(v*w for v,w in zip(head,[-2,-2,-4*inv(3)]))%p
        assert 3*tap%p == (5-s)%p
        E=(4*at(D,s)*tap+at(L,y))%p
        U=(D[1]+D[2]*(y+s))%p
        h=add(scale(H0,E),scale(E3,U))
        # Use normalized clocks only at these nonzero-gamma interpolation samples.
        h=[8*pow(g,3-i,p)*h_i%p for i,h_i in enumerate(h)]
        P=lambda e: (e*e-4*g*e+2*g*g)*(e-g*s)*(e-g*y)%p
        W=(k*P(c)+2*P(x))%p
        R=(2*at(h,c)-k*at(h,x))%p
        moments=[sum(v*inv(i+j+1) for i,v in enumerate(h))%p for j in range(5)]
        M=det([[moments[i+j] for j in range(3)] for i in range(3)])
        return W,R,M
    rows=[vals(s) for s in range(12)]
    f=[interp(range(n+1),[r[j] for r in rows[:n+1]]) for j,n in enumerate((2,3,9))]
    for j in range(3):
        assert all(at(f[j],s)==r[j] for s,r in enumerate(rows))
    return syl(f[0],f[1],2,3),syl(f[0],f[2],2,9)

def main():
    assert (88**3-4*88**2-88+2)%p==0 and (3*88**2-8*88-1)%p
    points=list(range(1,83))
    data=[sample(g) for g in points]
    f=interp(points[:27],[r[0] for r in data[:27]])
    q=interp(points[:79],[r[1] for r in data[:79]])
    assert (len(f),len(q),f[-1],q[-1])==(27,79,68,98)
    assert all((at(f,g),at(q,g))==r for g,r in zip(points,data))
    h,a,b=egcd(f,q)
    assert h==[1] and add(mul(a,f),mul(b,q))==[1]
    rows=(f,q,a,b);digest=sha256((';'.join(','.join(map(str,f)) for f in rows)).encode()).hexdigest()
    assert digest=='381d42a1a54c418c595e76272bc50b8f80f7e0e15c71902739921b7318f3f299'
    print('stdlib p=193,u=88: 82 diagonal and 12 fourth-clock samples each; fixed Sylvester sizes 5,11')
    print('degrees',len(f)-1,len(q)-1,'leading',f[-1],q[-1],'Bezout degrees',len(a)-1,len(b)-1)
    print('coefficientwise Bezout=1; digest='+digest)
    if '--vectors' in argv:
        for name,row in zip(('f','q','a','b'),rows): print('def '+name+' : List Nat := '+str(row))
if __name__=='__main__':main()
