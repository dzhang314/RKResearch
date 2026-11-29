#!/usr/bin/env python3
"""Factorization by reverse multiplication, checking the exact integers and cutoff."""
from pathlib import Path
import math,hashlib
here=Path(__file__).resolve().parent
fc=[
 ('geometry-guard',{2:40,3:30,5:24,7:7,251:6,3371:1}),
 ('physical-common',{2:199,3:273,5:104,7:13,13:9,17:2,29:9,47:7,61:1,97:1,113:77,251:20,1597:1})]
for name,ps in fc:
 N=int((here/(name+'.hex')).read_text().strip(),16)
 assert all(p>1 and all(p%j for j in range(2,math.isqrt(p)+1))for p in ps)
 assert math.prod(p**e for p,e in ps.items())==N
 print(name,N.bit_length(),'bits',' * '.join(str(p)+'^'+str(e)for p,e in ps.items()),'verified')
n=104936;B=66712;g=59
assert n+1>B and (n+1-B)**2>4*g*g*n and (n-B)**2<=4*g*g*(n-1)
print('uniform smooth-projective normalization genus <=59; geometric boundary <=66712; minimum sufficient Weil integer 104936')
