#!/usr/bin/env python3
from itertools import combinations
from math import prod
import sympy as S

T=S.symbols("T")
D=(1,-27,225,-825,1485,-1287,429)
den=[S.prod(n-T for n in range(2,j+2)) for j in range(6)]
num=[S.factorial(j+1) for j in range(6)]
EXPECTED={
    1361:([228,425,610,752,937,1134],(477,1333,1232,67,1342)),
    1237:([184,435,507,731,803,1054],(330,117,1059,160,1040)),
}

def run(p):
    expected_roots,expected=EXPECTED[p]
    assert S.isprime(p) and 429%p
    roots=[r for r in range(p) if sum(v*pow(r,j,p) for j,v in enumerate(D))%p==0]
    assert roots==expected_roots and 0 not in roots and 1 not in roots
    def poly(labels):
        a=[1]
        for z in labels:
            b=[0]*(len(a)+1)
            for j,v in enumerate(a):
                b[j]=(b[j]-z*v)%p
                b[j+1]=(b[j+1]+v)%p
            a=b
        return a
    def integral(a,t,d):
        return sum(v*pow(t,j+d+1,p)*pow(j+d+1,-1,p)
                   for j,v in enumerate(a))%p
    def witness(values):
        return next(v for v in values if v)
    repeat,dormant,regular,singular,third=[],[],[],[],[]
    for t in roots:
        for A in combinations([x for x in roots if x!=t],3):
            repeat.append(witness(integral(poly([*A,t]),t,d) for d in (1,2)))
            dormant.append(witness(integral(poly(A),t,d) for d in (1,2,3)))
            v=poly([*(x*pow(t,-1,p)%p for x in A),1])
            eqs=[]
            for i in (0,1):
                F=S.Poly(S.expand(sum(v[j]*num[j+i]*S.cancel(den[4+i]/den[j+i])
                                      for j in range(5))),T,modulus=p)
                assert F.degree()==4 and F.eval(0)==0
                eqs.append(F.exquo(S.Poly(T,T,modulus=p)))
            assert all(f.degree()==3 for f in eqs)
            value=int(eqs[0].resultant(eqs[1]))%p
            assert value,(p,t,A)
            regular.append(value)
            for tpar in (2,3,4):
                start=tpar-1
                m=[0]*6
                m[start]=1
                for j in range(start,5):
                    m[j+1]=(j+2)*pow(j+2-tpar,-1,p)*m[j]%p
                singular.append(witness(sum(v[j]*m[j+i] for j in range(5))%p
                                        for i in (0,1)))
    labels=[1]+roots
    for c in labels:
        for a,b in combinations([x for x in labels if x!=c],2):
            value=(c*(a*a+b*b-4*a*b)+a*b*(a+b))%p
            assert value,(p,a,b,c)
            third.append(value)
    cases=[repeat,dormant,regular,singular,third]
    assert [len(V) for V in cases]==[60,60,60,180,105]
    outcome=tuple(prod(V)%p for V in cases)
    assert outcome==expected
    print(p,"repeat, dormant, regular resultant, singular, third-label products:",outcome)
for p in EXPECTED:
    run(p)
