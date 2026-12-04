from fractions import Fraction as Q

def mul(p,q):
    out=[Q(0)]*(len(p)+len(q)-1)
    for i,v in enumerate(p):
        for j,w in enumerate(q):
            out[i+j]+=v*w
    return out

def primitive(p):
    return [Q(0)]+[v/(i+1) for i,v in enumerate(p)]

def value(p,x):
    return sum(v*x**i for i,v in enumerate(p))

P=[-Q(4,35),Q(6,7),-Q(12,7),Q(1)]
for s in (1,2,3):
    assert value(primitive([Q(0)]*s+P),1)==0
Z2=[Q(0),Q(0),Q(1)]
A=mul(Z2,[Q(1),-Q(2),Q(1)])
B1=[v/210 for v in mul(A,mul([-Q(2),Q(5)],[-Q(6),Q(7)]))]
B2=[v/210 for v in mul(mul(A,[Q(0),Q(1)]),[Q(8),-Q(35),Q(30)])]
assert primitive(mul(P,[Q(0),-Q(1),Q(1)]))==B1
assert primitive(mul(P,[Q(0),Q(0),-Q(1),Q(1)]))==B2
assert value([8,-35,30],Q(2,5))==-Q(6,5)
assert value([8,-35,30],Q(6,7))==Q(2,49)
print("All three moments, both exact factorizations, and both remaining guards passed.")
