"""Exact degree-six/degree-four orthogonality and common-root check."""
from fractions import Fraction as F

# Ascending integer coefficients, constant-first.
D = [1,-27,225,-825,1485,-1287,429]
R = [
    [1,-14,56,-84,42],
    [3,-32,108,-144,66],
    [7,-63,189,-231,99],
    [14,-112,308,-352,143],
    [126,-924,2376,-2574,1001],
]
def pairing(f,shift,k):
    return sum(F(a,(k+j+shift+1)*(k+j+shift+2))
               for j,a in enumerate(f))
assert all(pairing(D,i,1)==0 for i in range(6))
p=101

def trim(a):
    a=[x%p for x in a]
    while a and not a[-1]:
        a.pop()
    return a

def remainder(a,b):
    a=trim(a); b=trim(b)
    while a and len(a)>=len(b):
        sh=len(a)-len(b)
        z=a[-1]*pow(b[-1],-1,p)%p
        for m,c in enumerate(b):
            a[m+sh]=(a[m+sh]-z*c)%p
        a=trim(a)
    return a

for k,r in enumerate(R,1):
    assert all(pairing(r,i,k)==0 for i in range(4))
    assert D[-1]%p and r[-1]%p
    a,b=trim(D),trim(r)
    while b:
        a,b=b,remainder(a,b)
    assert len(a)==1
    print(f'k={k}: exact beta orthogonality and gcd 1 mod {p}')
