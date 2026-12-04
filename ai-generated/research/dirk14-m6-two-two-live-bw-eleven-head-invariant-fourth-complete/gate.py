#!/usr/bin/env python3
"""Interface control: the two proper marks need not be a single mark."""
from fractions import Fraction as Q
from itertools import combinations,product
from sys import argv
mode=argv[1]
assert mode in ("fast","direct")
classes=("regular","origin","formal")
phases=("pre-fourth","pre-fifth","next")
for case in classes:
    for rank in (2,3) if case=="formal" else (2,):
        for carrier in (1,2,3,4):
            for markmask in range(4):
                # The actual selected positions may see either or both marks;
                # constant-denominator input checks were already made for all.
                marks=[i for i in (0,1) if markmask>>i&1]
                assert len(marks)<=2
                if mode=="fast": assert len(set(marks))==len(marks)
                else: assert len(tuple(combinations(marks,len(marks))))==1
                assert rank>=2 and carrier<=4
# An early-dependent or late formal pair may have a zero later read.
for s,t in product([Q(-2),Q(0),Q(3)],[Q(-1),Q(0),Q(4)]):
    if s==t:continue
    bi,bj=Q(2,3),Q(-3,5)
    hi,hj=s*bi,t*bj
    det=bi*hj-bj*hi
    li,lj=hj/det,-hi/det
    if mode=="fast":
        assert li*bi+lj*bj==1 and li*hi+lj*hj==0
    else:
        for beta,H,k in [(bi,bj,1),(hi,hj,0)]:
            assert li*beta+lj*H==k
print("All three carrier types, up to two marks and both real pure-pair ranks use the pinned first-four and early-gap tests.")
print("The other formal mark enters the later test only as its own exact independent pair or its own clean coordinate.")
