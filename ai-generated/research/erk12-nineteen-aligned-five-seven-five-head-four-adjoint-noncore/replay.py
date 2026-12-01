"""Fixed cubic and genuine F7/grade-6 double primitive gate."""
from fractions import Fraction
from itertools import combinations, permutations
from math import prod, isqrt

PRIME=479
XI=[64,163,240,317,416]
D=[-1,20,-120,300,-330,132]

def mul(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,u in enumerate(a):
        for j,v in enumerate(b):
            c[i+j]+=u*v
    return c

def primitive(a,y):
    return sum(Fraction(v,i+1)*y**(i+1) for i,v in enumerate(a))

def jf42(y):
    return y*y*(792*y**5-2310*y**4+2520*y**3-1260*y*y+280*y-21)

def g60(a,b,c,x,y):
    u,v,w=-a*b*c,a*b+a*c+b*c,-(a+b+c)
    return -30*x*u*y*y+20*(u-x*v)*y**3+15*(v-x*w)*y**4+12*(w-x)*y**5+10*y**6

def main():
    assert all(PRIME%k for k in range(2,isqrt(PRIME)+1))
    assert len(set(XI+[0,1]))==7
    assert all(sum(a*x**i for i,a in enumerate(D))%PRIME==0 for x in XI)
    assert all(sum(i*a*x**(i-1) for i,a in enumerate(D) if i)%PRIME!=0 for x in XI)
    assert 132%PRIME and 60%PRIME and 42%PRIME
    out=[]
    for a,b,c in combinations([0]+XI,3):
        Z3=mul(mul([-a,1],[-b,1]),[-c,1])
        for x,y in permutations([q for q in XI if q not in (a,b,c)],2):
            G=mul([0,-x,1],Z3)
            for q in (x,y):
                assert 60*primitive(G,q)==g60(a,b,c,x,q)
                assert 42*primitive([0]+D,q)==jf42(q)
            v=(jf42(x)*g60(a,b,c,x,y)-jf42(y)*g60(a,b,c,x,x))%PRIME
            assert v
            out.append(v)
    assert len(out)==80 and prod(out)%PRIME==363
    print('80 fixed original F7 trace gates; scaled product 363 mod 479')

if __name__=='__main__':
    main()
