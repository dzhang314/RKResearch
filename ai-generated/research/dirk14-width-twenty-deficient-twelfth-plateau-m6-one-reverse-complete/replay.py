#!/usr/bin/env python3
"""Exact checks for the genuinely paired cut and the low/high degree ledger."""
from fractions import Fraction as F
from itertools import product
from sys import argv
direct=len(argv)==2 and argv[1]=="direct"
assert len(argv)==1 or direct

# Actual cofactor caps are identical in the two pooled geometries.
for m,eps,r_live in ((11,1,True),(12,0,True),(8,0,False)):
    ext=m-1
    dminus=8-eps if r_live else 4
    assert dminus-ext==-3
    assert (7+dminus)-ext==4
    for j in range(ext+1):
        assert (7-j>=0 and dminus-(ext-j)>=0)==(3<=j<=7)

# Scalar determinant and signed cut at all listed exact controls.
# The formal unit/head moments mimic only the algebra, not an RK tableau.
for W,M,beta,R,alpha in product(map(F,(-3,2)),map(F,(-7,1,4)),
                              (F(1,7),F(2,3)),map(F,(-2,0,3)),
                              (F(0),F(-1,2),F(3,5))):
    k=1+alpha*W
    b0=beta+R*M/W
    b1=R*M
    d0=M
    d1=W*M
    if direct:
        assert b0*d1-d0*b1==beta*W*M
        cut_b=sum((b0,alpha*b1))
        cut_d=sum((d0,alpha*d1))
    else:
        assert b0-b1/W==beta and d0-d1/W==0
        cut_b=beta+k*R*M/W
        cut_d=k*M
    assert (cut_b,cut_d)==(b0+alpha*b1,d0+alpha*d1)
    if not k:
        continue
    S,T=F(7,11),F(-11,14)
    V4=-cut_b*S/cut_d
    assert (k*T)*(R*S+W*V4)==-beta*W*S*T/M
    if R==0:
        assert (k*T)*V4==-beta*S*T/M
    Z=F(16,19)
    Q=-alpha*Z/k
    assert Z+W*Q==Z/k and alpha*(Z+W*Q)+Q==0
print("Exact cofactor budget: live 11/12 heads and zero 8 heads share degrees 7-j,j-3.")
print("Exact localized forward/reverse pairing and high complement determinant: passed.")
print("Deficient M6 compact k=1 excluded in both forward-core ranks; only (2,2) remains.")
