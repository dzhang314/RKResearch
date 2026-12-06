#!/usr/bin/env python3
"""Independent scalar Hermite differences, including coalesced and distinct nodes."""
from analytic_newton import *
from math import comb

def deriv(kind,x,k):
    if kind=='exp':return (G.exp(x)/factorial(k),)
    if kind=='log':return (G.log(x)if not k else G.mpfr((-1)**(k-1))/(k*x**k),)
    s,c=G.sin_cos(x);a,b=((s,c),(c,-s),(-s,-c),(-c,s))[k%4]
    return (a/factorial(k),b/factorial(k))

def independent(kind,nodes,bits=4096):
    # Ordinary confluent triangular differences in extra-high precision.
    with G.context(precision=bits):
        x=sorted(map(G.mpfr,nodes));D=[deriv(kind,t,0)for t in x]
        for k in range(1,len(x)):
            D=[deriv(kind,x[i],k)if x[i]==x[i+k]else tuple((v-u)/(x[i+k]-x[i])for u,v in zip(D[i],D[i+1]))for i in range(len(D)-1)]
        return tuple(map(Q,D[0]))

def verify_tail():
    n=0
    for kind in ('exp','sincos','log'):
        for k in (1,2,5,19):
            for radius in (Q(0),Q(1,1024),Q(3,10),Q(7,8)):
                R=dyadic_upper(radius);assert R>=radius and (radius>=1 or R<1)
                for bits in (11,24,53,113,576):
                    L,it=tail_degree(kind,k,R,bits);m=L+1
                    if R:
                        term=R**m*comb(m+k-1,k-1)if kind=='log'else R**m/factorial(m)
                        ratio=R*Q(m+k,m+1)if kind=='log'else R/(m+1)
                        assert ratio<1 and term<=Q(2)**-bits*(1-ratio)
                    else:assert L==0
                    n+=1
    print('Independent exact tail inequalities:',n)

def main():
    verify_tail();count=0;worst={}
    for kind in ('exp','sincos','log'):
        for n in (2,7,12,20):
            designs=(
                [Q(3,2)]*n,
                [Q(3,2)]*(n//2)+[Q(3,2)+Q(2)**-20]+[Q(3,2)-Q(2)**-19]*(n-n//2-1),
                [Q(3,2)]*(n//2)+[Q(3,2)+Q(2)**-100]+[Q(3,2)-Q(2)**-99]*(n-n//2-1),
                [Q(3,2)]*(n//2)+[Q(3,2)]+[Q(3,2)+Q(1,2)]*(n-n//2-1),
                [Q(2,3)if j%3==0 else Q(3)if j%3==1 else Q(1,2)for j in range(n)])
            for design in designs:
                for bits in (11,24,53,113,576):
                    with G.context(precision=bits):
                        x=list(map(G.mpfr,design));C=Counter(G.mpfr);base=deriv(kind,x[0],0)
                        a=tuple(map(Q,divided_values(kind,x,base,C,bits)))
                    b=independent(kind,tuple(map(Q,x)))
                    b2=independent(kind,tuple(map(Q,x)),4608)
                    assert max(abs(v-w)for v,w in zip(b,b2)) < Q(2)**-900*(1+max(map(abs,b2)))
                    b=b2
                    k=n-1
                    with G.context(precision=768):
                        den=G.exp(G.mpfr(x[0]))/factorial(k)if kind=='exp'else (G.mpfr(1)/factorial(k)if kind=='sincos'else abs(G.mpfr(b[0])))
                        ratio=G.mpfr(max(abs(u-v)for u,v in zip(a,b)))/den*G.mpfr(2)**bits
                        assert ratio<128,(kind,n,bits,float(ratio))
                        key=(kind,bits);worst[key]=max(worst.get(key,0),float(ratio));count+=1
    print('Independent scalar divided differences:',count,'4096/4608-bit references agree to <2^-900 times 1+max magnitude')
    for (kind,bits),v in worst.items():print(kind,bits,'max normalized error / unit roundoff',format(v,'.9g'))
if __name__=='__main__':main()
