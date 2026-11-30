"""Exact fixed-divisor and diagonal guards, standard library only."""
from fractions import Fraction as F
from math import prod

D=[1,-27,225,-825,1485,-1287,429]

def trim(a):
    a=list(a)
    while a and not a[-1]:a.pop()
    return a

def add(a,b):
    z=[F(0)]*max(len(a),len(b))
    for i,v in enumerate(a):z[i]+=v
    for i,v in enumerate(b):z[i]+=v
    return trim(z)

def mul(a,b):
    if not a or not b:return []
    z=[F(0)]*(len(a)+len(b)-1)
    for i,v in enumerate(a):
        for j,w in enumerate(b):z[i+j]+=v*w
    return trim(z)

def div(a,b):
    a=trim(a);z=[F(0)]*max(0,len(a)-len(b)+1)
    while len(a)>=len(b):
        i=len(a)-len(b);s=F(a[-1],b[-1]);z[i]=s
        a=add(a,[F(0)]*i+[-s*x for x in b])
    return trim(z),a

def gcd(a,b):
    while b:a,b=b,div(a,b)[1]
    return [F(a0,a[-1]) for a0 in a]

def ev(a,x):
    y=0
    for v in a[::-1]:y=y*x+v
    return y

def test():
    # Coefficients in the parameter a of D(x)/[429(x-a)] after exact synthetic division.
    a=[0,1];PC=[[F(1)]]
    for b in D[-2:0:-1]:
        PC.append(add([F(b,429)],mul(a,PC[-1])))
    PC=PC[::-1]
    assert add([F(1,429)],mul(a,PC[0]))==[F(d,429) for d in D]
    num=[]
    den=[]
    for i,c in enumerate(PC):
        num=add(num,[F(0)]*(i+2)+[x/(i+2) for x in c])
        den=add(den,[F(0)]*(i+1)+c)
    # These are J[x P](a) and a P(a), respectively.
    assert gcd(num,D)==gcd(den,D)==[1]
    def modev(poly,x,p):
        return sum(c.numerator*pow(c.denominator,-1,p)*pow(x,i,p) for i,c in enumerate(map(F,poly)))%p
    for p in (1237,1361):
        roots=[i for i in range(p) if modev(D,i,p)==0]
        n=[modev(num,r,p) for r in roots]
        d=[modev(den,r,p) for r in roots]
        assert len(roots)==6 and all(n+d)
        all_read=[]
        for a in roots:
            coeffs=[modev(c,a,p) for c in PC]
            for r in roots:
                y=sum(c*pow(r,j+2,p)*pow(j+2,-1,p) for j,c in enumerate(coeffs))%p
                assert y
                all_read.append(y)
        assert len(all_read)==36
        print("split",p,"diagonal numerator product",prod(n)%p,"denominator product",prod(d)%p,
              "all clean contact products",prod(all_read)%p)
    assert sum(F(c,(i+1)*(i+2)) for i,c in enumerate(D))==F(1,56)
    print("exact synthetic quintic divisors and two rational gcd guards: OK")
if __name__=="__main__":test()
