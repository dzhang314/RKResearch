#!/usr/bin/env python3
from flint import fmpq_mpoly_ctx
C=fmpq_mpoly_ctx.get(('s','u0','u1','v0','v1','b0','b1'))
s,u0,u1,v0,v1,b0,b1=C.gens()
changed=(s*u0+(1-s)*u1)*(s*v0+(1-s)*v1)-s*u0*v0
assert changed==(1-s)*(u1*v1-s*(u0-u1)*(v0-v1))
assert (b0+b1)*(b0*u0*u0+b1*u1*u1)-b0*b1*(u0-u1)**2==(b0*u0+b1*u1)**2
print('exact lower shear product correction and signed two-row variance identity')
