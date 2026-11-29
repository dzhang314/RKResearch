#!/usr/bin/env python3
"""Size-only absolute bound and fast-enough per-prime sieve (not a sweep)."""
from pathlib import Path
import sys,math
from contextlib import redirect_stdout
import io
here=Path(__file__).resolve().parent
# Prior geometric packet locates its own adjacent degree.py; suppress its separate scout transcript here.
f=here.parent/'erk10-fifteen-cofinite-ramification/ramification.py'
ns={'__file__':str(f),'__name__':'geometric_sieve'}
with redirect_stdout(io.StringIO()):exec(compile(f.read_text(),str(f),'exec'),ns)
cy=ns['ct'];Q=ns['Q'];L=ns['LC'];r=ns['rr0'];good=ns['good_geometry']
V=int((here/'physical-vertical.hex').read_text().strip(),16)
def bits(a):return sum(abs(int(c))for c in a.all_coeffs()).bit_length()
# Hadamard: Sylvester determinant has deg(B) rows of translates of A and vice versa.
# The smaller rational disc(Q) divides Res(Q,Q'); testing Q's lc is already in ct.
G=(int(cy).bit_length()+(Q.degree()-1)*bits(Q)+Q.degree()*bits(Q.diff())+
   r.degree()*bits(L)+L.degree()*bits(r))
B=G+V.bit_length()
print('geometric vertical product |ct * disc(Q) * Res(L,r)| < 2^',G)
print('physical vertical integer bit length',V.bit_length())
print('global product bound < 2^',B,'; all primes p>=2^'+str(B)+' are automatically good')
D=365016+780+214*12+624+48
n=845280
assert n+1>D and (n+1-D)**2>518**2*n and (n-D)**2<=518**2*(n-1)
print('excluded geometric points <=',D,'; p+1-518 sqrt(p)>D for all p >=',n)
from sympy import isprime
for p in (167,845287,1000003,1000000007):
 assert isprime(p)
 a,b=bool(good(p)),V%p!=0
 print('prime',p,'geometry and physical good?',a,b,'quantitative theorem applies?',p>=n and a and b)
