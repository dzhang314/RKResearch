#!/usr/bin/env python3
"""Exact scalar checks for the sole-ghost live-defect exit, using integers only."""

L = [1,-42,420,-1680,3150,-2772,924]
D = [-1,20,-120,300,-330,132]
XD = [0]+D
assert [k*L[k] for k in range(1,len(L))] == [42*d for d in D]

def ev(f,x):
    z=0
    for a in f[::-1]:
        z=z*x+a
    return z

R=[52,81,91,101,130]
assert len(set(R))==5 and all(ev(D,x)%181==0 for x in R)
assert 132%181 and set(3*x%181 for x in R).isdisjoint(4*x%181 for x in R)

def add(a,b):
    return [((a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0))
            for i in range(max(len(a),len(b)))]
def smul(a,p):
    return [a*t for t in p]
def mul(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,ai in enumerate(a):
        for j,bj in enumerate(b):
            c[i+j]+=ai*bj
    return c

def det(a,b,c):
    return add(add(mul(a[0],add(mul(b[1],c[2]),smul(-1,mul(b[2],c[1])))),
        smul(-1,mul(a[1],add(mul(b[0],c[2]),smul(-1,mul(b[2],c[0])))))),
        mul(a[2],add(mul(b[0],c[1]),smul(-1,mul(b[1],c[0])))))

# The remainder of X^k is A_k v^k/10^k + B_k v^(k-1)X/10^k.
AB=[(1,0)]
for _ in range(6):
    a,b=AB[-1]; AB.append((-3*b,10*a+12*b))
b0=[f+[0]*(7-len(f)) for f in [L,D,XD]]
def row(m):
    return [[a*4**(6-k)*m**k for k,a in enumerate(f)] for f in b0]
r0=[[a*10**(6-k)*AB[k][0] for k,a in enumerate(f)] for f in b0]
r1=[[f[k]*10**(6-k)*AB[k][1] for k in range(1,7)] for f in b0]
d4,d3=det(row(4),r0,r1),det(row(3),r0,r1)
p=[35000,-693000,6306300,-34631940,126534222,-321275340,577673622,
   -737952930,662573439,-406590030,161363664,-37047780,3704778]
q=[4480000,-78624000,637358400,-3134995920,10301227596,-23596957584,
   38395685448,-44539129800,36462457152,-20504262240,7503185844,
   -1600464096,150043509]
assert d4==[0,0]+smul(-1638400000000,p)+[0,0,0]
assert d3==[0,0]+smul(4800000000,q)+[0,0,0]
a=[-2,-5,2,-2,4,-1,0,-5,2,5,-1,-2]
b=[-6,3,6,-6,0,4,-6,6,4,-5,3,-3]
assert [p[-1]%13,q[-1]%13]==[12,5]
assert [x%13 for x in add(mul(a,p),mul(b,q))]==[1]+[0]*23
print("PASS: all ratio181, degree-12 determinant identities and degree-preserving Bezout13")
