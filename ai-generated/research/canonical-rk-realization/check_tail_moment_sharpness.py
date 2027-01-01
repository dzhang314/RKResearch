"""Sharp finite-block examples over distinct signed nonzero rational nodes."""
from fractions import Fraction as Q
from math import prod

def check(xs):
    w=[1/(x*x*prod(x-y for y in xs if x!=y)) for x in xs]
    M=lambda k:sum(a*x**k for x,a in zip(xs,w))
    assert all(M(k)==0 for k in range(2,len(xs)+1))
    assert M(1)==-1/prod(-x for x in xs)!=0
    return len(xs)

def main():
    count=0; moments=0
    for n in range(1,41):
        for xs in ([Q(i+1) for i in range(n)],
                   [Q((-1)**i*(i+1),2*i+3) for i in range(n)],
                   [Q(1,i+1) for i in range(n)]):
            moments+=check(xs);count+=1
    print(count,"sharp examples,",moments,"exact moment checks")
if __name__=="__main__":main()
