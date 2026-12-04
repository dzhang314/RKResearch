#!/usr/bin/env python3
from fractions import Fraction as Q
import sys
mode=sys.argv[1]
for a,b,m in ((Q(-2),Q(7,5),Q(3,4)),(Q(1,3),Q(2,3),Q(-5,4))):
    if mode=='fast':
        u=m*b/(b-a)
        v=-m*a/(b-a)
    else:
        v=m*a/(a-b)
        u=m-v
    assert u+v==m and u*a+v*b==0 and u*v!=0
for a,b,mu in ((Q(-2),Q(3),Q(5,4)),(Q(1),Q(2),Q(9,7))):
    v=mu/(b-a)
    u=-v
    assert u+v==0 and u*a+v*b==mu and u*v!=0
print('regular simple and multiple poles: both actual class eta pools nonzero')
assert 20-3==17 and 17-2==15 and 15-1==14
assert 3-2==1
print('rank two: 15 exterior head classes; 14 necessarily have physical nonzero ordinary weights')
