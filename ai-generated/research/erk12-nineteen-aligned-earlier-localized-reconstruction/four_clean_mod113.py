from itertools import permutations

p = 113
D = [-1, 20, -120, 300, -330, 132]
roots = [x for x in range(p) if sum(c * pow(x,i,p) for i,c in enumerate(D)) % p == 0]
assert roots == [7,21,57,93,107]
d = [c * pow(D[-1], -1, p) % p for c in D]

def value(prior, endpoint=None):
    x,y=prior[:2]
    coeff=d[:]
    for t in prior:
        q=[0]*(len(coeff)-1)
        for i in reversed(range(len(q))):
            q[i]=(coeff[i+1] + (t*q[i+1] if i+1<len(q) else 0))%p
        assert (coeff[0]+t*q[0])%p==0
        coeff=q
    if endpoint is not None:
        c=[0]*(len(coeff)+1)
        for i,v in enumerate(coeff):
            c[i]-=endpoint*v
            c[i+1]+=v
        coeff=c
    assert len(coeff)==4 and coeff[-1]==1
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
