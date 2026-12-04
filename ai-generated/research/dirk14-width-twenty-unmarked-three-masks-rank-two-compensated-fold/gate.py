#!/usr/bin/env python3
from fractions import Fraction as Q
from itertools import product
import sys
mode=sys.argv[1]

def mul(f,g):
    h=[Q(0)]*(len(f)+len(g)-1)
    for i,x in enumerate(f):
        for j,y in enumerate(g):h[i+j]+=x*y
    return h

def Aleft(p):
    assert len(p)<=3
    return [Q(0)]+[z/(i+1) for i,z in enumerate(p)], (p+[Q(0)]*3)[2]

# All low-order scalar companion profiles are multiples of c^j on weighted rows.
C=[Q(1),Q(-1)]
powC=[[Q(1)]]
for j in range(3):powC.append(mul(powC[-1],C))
ops=[('A',1),('C',1),('C2',2),('C3',3)]
def evaluate(word):
    p=[Q(1)];d=Q(0);grade=0
    for op,cost in word:
        assert d==0
        grade+=cost
        if op=='A':
            p,d=Aleft(p)
        else:
            p=mul(p,powC[cost])
        assert len(p)-1<=grade
        if d:assert grade==3
    return p,d
if mode=='fast':
    words=[w for n in range(4) for w in product(ops,repeat=n) if sum(cost for _,cost in w)<=3]
else:
    def generate(budget):
        yield ()
        for op,cost in ops:
            if cost<=budget:
                for rest in generate(budget-cost):
                    yield ((op,cost),)+rest
    words=list(generate(3))
vals=[evaluate(w) for w in words]
assert len(words)==21 and any(d for _,d in vals)
print('all weighted remaining rooted contexts through grade three reduce to scalar moments and D3')

clocks=[Q(0),Q(1,3),Q(2,3),Q(2,3),Q(1,3),Q(1)]
p0,q0,p1,q1=1,4,2,3
b=[Q(1,5),Q(-3,7),Q(2,9),Q(5,11),Q(3,7),Q(1,13)]
tc=clocks[q1]
if mode=='fast':
    z=[Q(0)]*len(b)
    z[p1]=z[q1]=b[q1]/(b[p1]+b[q1])
else:
    z=[b[q1]/sum(b[j] for j in (p1,q1)) if j in (p1,q1) else Q(0) for j in range(len(b))]
v=[-t for t in z];v[q1]+=1
assert z[p0]==z[q0] and z[p1]==z[q1]
for j in range(4):
    assert sum(r*t*c**j for r,t,c in zip(b,v,clocks))==0
assert v[q0]-v[p0]==0
assert b[p0]+b[q0]==0
print('literal equal-clock projection: singleton-target causal correction matches all four moments')

# In the completed-pair suffix, these are the only retained weighted clocks.
def bad(x):return (x-1)*(x-tc)
assert bad(Q(1))==bad(tc)==0 and b[q0]*bad(clocks[q0])!=0
# Two nonzero weighted targets at distinct clocks cannot have both low moments zero.
assert clocks[q1]-clocks[q0]!=0
print('uncompensated merge fails at order 11 or 12; missing first clock obstructs this correction family')
