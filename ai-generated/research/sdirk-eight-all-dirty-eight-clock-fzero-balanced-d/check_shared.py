#!/usr/bin/env python3
"""F=0, balanced two D endpoints at the same physical clock, exact cubic norms."""
from norm_tools import *

g=(o/2,kap(u)/2,-kap(u)*C(u)/(2*D0(u)))
xs=(z,u,2*u)
M=interp(xs[1:],[(x-a)/h for x,h in zip(xs[1:],g[1:])])
T=interp(xs,g)
A0=interp(xs,[L4(x)/h for x,h in zip(xs,g)])
phase=(u,3*u-2,D0(u),kap(u),C(u))
role=tuple(x-d for x in xs[1:] for d in (z,a,-a))
front=(*phase,*role,M[1],at(M,a))
fix=3*M[1]+80*a*at(M,a)/9
def tr(A):
    return -35*(5*A[0]+UF(13)*A[2]/3)/12
E0,E1=fix+tr(A0),-tr(T)
J=-UF(12)/35
safe(front,*front,*M,*T,*A0,E0,E1)
t=strip(E0.numer.gcd(E1.numer),front)
print("trace-rank-loss degree",t.degree(),flush=True)
assert t.degree()==0
regular=(*front,E0,E1,-J*E1-E0)
H=[]
Y=[]
for i,h,gn,gd in [(1,-v,kap(v),2),(2,-2*v,-kap(v)*C(v),2*D0(v))]:
    H.append((-J*E1)*at(M,h)*gn-E0*(h-a)*gd)
    Y.append((-J*E1)*(at(A0,h)*gn*gd+J*gn**2)
             -E0*(J*at(T,h)*gn*gd+L4(h)*gd**2))
f=lp(H[0],regular)
assert len(f)==4 and f[-1]
assert strip(f[-1].to_sym(),regular).degree()==0
ret=None
for eq in (H[1],Y[0],Y[1]):
    n=norm(lp(eq,regular),f)
    print("raw norm degree",n.degree(), flush=True)
    w=strip(n,regular)
    print("guarded norm degree",w.degree(),flush=True)
    ret=w if ret is None else ret.gcd(w)
    print("retained projection degree",ret.degree(),flush=True)
assert ret is not None
rear_guards=(v,3*v-2,D0(v),kap(v),C(v),
    *(t-c0 for t in (-v,-2*v) for c0 in (z,a,-a,u,2*u)))
for p,_ in ret.factor_list()[1]:
    raw,valid,filtered=fiber((H[0],H[1],*Y),rear_guards,p)
    print("fiber",p.degree(),"raw",raw,"retained",valid,"removed guard(s)",filtered,flush=True)
    assert valid==0
