from math import isqrt

def refined_jump(n):
    g = max(0, (isqrt(n + 1) - 2) // 2)
    while (2*g+3)*(2*g+1) < n:
        g += 1
    return g

def original_jump(n):
    g = max(0, (isqrt(n) - 3) // 2)
    while (2*g+3)**2 < n:
        g += 1
    return g

def bound(p, jump, extra=0):
    return extra + sum(jump(min(j+1,p-j)) for j in range(p))

for p in (20,50,71,100,128,200,256,1000,10000):
    print(p, bound(p,original_jump),bound(p,refined_jump,1),(3*p+1)//2)

assert bound(71,refined_jump,1) > (3*71+1)//2
assert refined_jump(36) >= 2
# The increments of the reflected sum are nondecreasing:
for p in range(1,500):
    assert bound(p+1,refined_jump,1)-bound(p,refined_jump,1) == refined_jump((p+2)//2)

def further(p):
    d=(p-1)//2
    s=b=0
    for j in range(p):
        m=min(j+1,p-1-j) if j+1<=d else min(j,p-1-j)
        b=max(b,s+m+1)
        s+=refined_jump(m+1)
    return b
print('further finite refinements')
for p in (20,50,71,100,128,200,256,1000,10000):
    print(p,further(p))
assert further(256)==858

def closed(p):
    M=isqrt((p+1)//8)
    S=M*(p+2)-4*M*(M+1)*(2*M+1)//3
    return S
for p in range(1,1001):
    assert bound(p,refined_jump)==closed(p)
    if p>=5:
        assert 3+closed(p)+refined_jump((p-1)//2+1)<=further(p)
print('closed-sum identity verified for p=1..1000')
for p in range(141,256):
    assert 25*(3+closed(p))**2>=p**3
print('finite 1/5 bound verified for p=141..255; analytical tail from 256')
def explicit(p):
    s=b=0
    for j in range(p):
        m=min(j+1,p-j)
        if m>j and 2*m>p:
            m=j
        b=max(b,s+m+1)
        s+=refined_jump(m+1)
    return b
assert explicit(256)==863
print('explicit first-stage refinement p=256:',explicit(256))
