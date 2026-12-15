from itertools import permutations
import sys

p = 113
D = [-1, 20, -120, 300, -330, 132]
roots = [x for x in range(p) if sum(c * pow(x,i,p) for i,c in enumerate(D)) % p == 0]
assert roots == [7,21,57,93,107]
d = [c * pow(D[-1], -1, p) % p for c in D]

def divide(coeff, t):
    q = [0]*(len(coeff)-1)
    for i in reversed(range(len(q))):
        q[i]=(coeff[i+1] + (t*q[i+1] if i+1<len(q) else 0))%p
    assert (coeff[0]+t*q[0])%p==0
    return q


def fit(prior, endpoint=None):
    coeff=d[:]
    for t in prior:
        coeff=divide(coeff,t)
    if endpoint is not None:
        c=[0]*(len(coeff)+1)
        for i,v in enumerate(coeff):
            c[i]-=endpoint*v
            c[i+1]+=v
        coeff=c
    assert len(coeff)==4 and coeff[-1]==1
    return coeff


def value(prior, endpoint=None):
    x,y=prior[:2]
    coeff=fit(prior,endpoint)
    def I(k,t):
        return sum(c*pow(t,k+i+1,p)*pow(k+i+1,-1,p)
                   for i,c in enumerate(coeff))%p
    def JF(t):
        return sum(c*pow(t,i+2,p)*pow(i+2,-1,p) for i,c in enumerate(D))%p
    return (JF(x)*(I(2,y)-x*I(1,y))-JF(y)*(I(2,x)-x*I(1,x)))%p

for n,e,expected in [(2,None,24),(3,0,49),(3,1,101)]:
    product=1
    for tup in permutations(roots,n): product=product*value(tup,e)%p
    assert product==expected
    print(n,e,product)

if "--barycentric" in sys.argv[1:]:
    W = {t: sum(c*(pow(i+3,-1,p)-pow(i+2,-1,p))
                for i,c in enumerate(divide(d,t)))%p for t in roots}
    assert list(W.values()) == [90,36,6,36,90]
    product=1
    for x,y,z in permutations(roots,3):
        coeff=fit((x,y,z),0)
        def E(t):
            return sum(c*(pow(t,i+2,p)*pow(i+2,-1,p)-x*pow(t,i+1,p)*pow(i+1,-1,p))
                       for i,c in enumerate(coeff))%p
        product=product*(W[y]*E(y)-W[x]*E(x))%p
    assert product==67
    print("barycentric",product)
