from itertools import combinations
from math import prod

p=479
D=(-1,20,-120,300,-330,132)
roots=(64,163,240,317,416)


def mul(a,b):
    return tuple(sum(a[i]*b[j-i] for i in range(len(a)) if 0<=j-i<len(b))
                 for j in range(len(a)+len(b)-1))


def hull(xs):
    a=(1,)
    for x in xs: a=mul(a,(-x,1))
    return a


assert all(p%i for i in range(2,22))
assert [a%p for a in D]==[132*a%p for a in hull(roots)]
gates=[]
for x in roots+(1,):
    for k in range(5):
        for rs in combinations([r for r in (0,)+roots if r!=x],k):
            P=hull(rs)
            gates.append(sum(a*pow(x,i+2,p)*(60//(i+2)) for i,a in enumerate(P))%p)
assert len(gates)==212 and prod(gates)%p==73


def scaled_integral(P):
    return sum(a*(27720//(i+1)) for i,a in enumerate(P))


assert sum(D)==1 and D[0]==-1
assert scaled_integral(D)==0 and scaled_integral(mul(D,D))==1320
print("EXACT: 212 primitive gates, product 73 modulo 479; JD(1)=0 and integral D²=1/21")
