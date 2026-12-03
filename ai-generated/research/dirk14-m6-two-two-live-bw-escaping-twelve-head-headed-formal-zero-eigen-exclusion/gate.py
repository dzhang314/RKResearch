#!/usr/bin/env python3
"""Exact raw selector checks for a headed proper clean with optional literal h mask."""
from fractions import Fraction as F
import sys
assert sys.argv[1:] in (["fast"],["direct"])
direct=sys.argv[1:]==["direct"]
count=0
for g in (0,1):
    for r in (F(13,7),F(-3,5),F(11,8)):
        for b in (F(-7,13),F(2,3)):
            u=[F(1)]*(2+g)
            w=[F(0),r]+([F(0)] if g else [])
            bvec=[F(17,21),b]+([F(0)] if g else [])
            if direct:
                quotient=w[1]
            else:
                num=sum(b0*u0*w0 for b0,u0,w0 in zip(bvec,u,w))
                den=sum(b0*w0*w0 for b0,w0 in zip(bvec,w))
                quotient=den/num
            assert quotient!=0
            Za=[x-y/quotient for x,y in zip(u,w)]
            assert Za==[1,0]+([1] if g else [])
            assert sum(x*y*y for x,y in zip(bvec,Za))==F(17,21)
            if g: Za[2]-=1
            assert Za==[1,0]+([0] if g else [])
            count+=1
print(f"All {count} exact signed rank-two clean selector controls, including the optional literal h-mask, reduce to the live clean raw.")
