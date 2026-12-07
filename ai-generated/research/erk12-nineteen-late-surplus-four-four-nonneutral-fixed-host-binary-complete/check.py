"""Exact J^2 D veto for every fixed binary repeated-six/seven inlet."""
if not __debug__:
    raise RuntimeError("Run without Python optimization.")
from itertools import combinations
from functools import reduce

p=283

def trim(a):
    a=[x%p for x in a]
    while len(a)>1 and not a[-1]:
        a.pop()
    return a

def add(a,b):
    return trim([(a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0)
                 for i in range(max(len(a),len(b)))])

def sc(a,t):
    return trim([x*t for x in a])

def sub(a,b):
    return add(a,sc(b,-1))

def mul(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j]=(c[i+j]+x*y)%p
    return trim(c)

def div(a,b):
    a=trim(a)
    Q=[0]*max(1,len(a)-len(b)+1)
    while any(a) and len(a)>=len(b):
        k=a[-1]*pow(b[-1],-1,p)%p
        d=len(a)-len(b)
        Q[d]=k
        a=sub(a,[0]*d+sc(b,k))
    return trim(Q),a

def ev(a,x):
    return reduce(lambda v,c:(v*x+c)%p,a[::-1],0)

def gcd(a,b):
    while any(b):
        a,b=b,div(a,b)[1]
    return sc(a,pow(a[-1],-1,p))

nodes=tuple(x for x in range(p)
            if ev([-1,20,-120,300,-330,132],x)==0)
assert nodes==(69,106,142,178,215)
assert 132%p and 60%p
count=0
lead_product=1
for roots in combinations(nodes,3):
    P=reduce(lambda f,x:mul(f,[-x,1]),roots,[1])
    other=[x for x in nodes if x not in roots]
    for a,K in (other,other[::-1]):
        assert a and K and a!=K and ev(P,K)
        # P(K) s^3 - P(s) K^2(2s-K)=0, s!=K.
        f=sub([0,0,0,ev(P,K)],sc(mul(P,[-K,2]),K*K))
        F,rem=div(f,[-K,1])
        assert rem==[0] and len(F)==4 and F[-1]==(-2*K*K)%p
        # 60/a^3 times J^2[X(X-s)(X-2s)(X-K)](a).
        G=trim([2*a**3-3*K*a*a,-9*a*a+15*a*K,10*a-20*K])
        assert gcd(F,G)==[1], (roots,a,K)
        count+=1
        lead_product=lead_product*F[-1]%p
assert (count,lead_product)==(20,204)
print('mod283 fixed proper roots:',nodes)
print('20 ordered binary repeated inlets; residual-cubic leader product204; all gcd1')
