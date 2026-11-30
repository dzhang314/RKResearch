"""The earliest causal gate for degree-seven V7 receivers on the exact cubic bank."""
from early import *
from literal import rem_ask

L=lambda p:sum(A(v)/((j+1)*(j+2))for j,v in enumerate(p))
T=lambda j:mul([A(1),A(-1)],[A(Q(i+1,(j+1)*(j+2)))for i in range(j+1)])
Z=nod([A(0),A(e),A(x),d])
M=[[L([A(0)]*(j+i)+Z)for j in range(4)]for i in range(4)]
Q3=[rect(M,[L(mul(T(i),[A(0)]*j+Z))for i in range(4)],4)
    for j in range(3)]

def poly(a):
    p=list(a)
    while p and not p[-1]:p.pop()
    return p
def divisor(a,b):
    aa,bb=poly(a),poly(b)
    assert bb
    bb=xy(bb,1/bb[-1])
    return poly(rem_ask(aa,bb))
def gcd(a,b):
    a,b=poly(a),poly(b)
    while b:a,b=b,divisor(a,b)
    return xy(a,1/a[-1])

assert all(Q3)
g=gcd(gcd(Q3[0],Q3[1]),Q3[2])
assert g==[A(1)]
print('Exact physical V7 degree-seven moment operator: three causal multipliers have gcd 1 over the cubic field.')
