#!/usr/bin/env python3
from fractions import Fraction as Q
from itertools import combinations
from math import factorial
expected=["-1/437070959015362560000","-1/522645438873600000000","-1/1049317183350374400000","-73/170432064389486592000000","-1/72845159835893760000000","-1/63746018888535244800000","-19/1939138154831491891200000","-1/5463944476160163840000000","-1/3787379208655257600000000","-1/231398048565382938624000000"]
def row(i):
    return [Q(factorial(i)*factorial(j),factorial(i+j+1)*s) for j,s in zip(range(2,6),[1,3,8,20])]
def det(u,v):
    w=lambda i,j:u[i]*v[j]-u[j]*v[i]
    A,B,C,D,E,F=w(2,3),-w(1,3),w(1,2),w(1,2)+w(0,3),-w(0,2),w(0,1)
    return A*(D*F-E**2)-B*(B*F-E*C)+C*(B*E-D*C)
for (i,j),v in zip(combinations(range(2,7),2),expected,strict=True):
    value=det(row(i),row(j));assert value==Q(v) and value<0 and value.numerator%1009 and value.denominator%1009
    print('degrees',i,j,':',value)
print('ten leading monomial wedges nonzero over Q and modulo 1009; cleared minor degrees 1 through 7, hence at most 18 nonzero-scale candidates')
