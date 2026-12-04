#!/usr/bin/env python3
"""The first three distinct ordinary tail columns preclude an affine D3/nu relation."""
import sympy as s

a,z,v,t=s.symbols("a z v t")
p,eta0=s.symbols("p eta0")
B0=2*a*v/3

def column(x,receivers):
    k=len(receivers)
    V=s.Matrix([[r**j for r in receivers]for j in range(k)])
    b=s.Matrix([x**(j+1)/(j+1)-p*c for j,c in enumerate([1,a,B0][:k])])
    reads=list(map(s.factor,V.inv()*b))
    d=s.factor(sum(r**3*w for r,w in zip(receivers,reads))-x**4/4)
    return reads,d

pv=v*v/(2*a)
rv=-v**4/4
wz,rz0=column(z,[v,0])
pz=s.solve(wz[0]*v*v-z**3/3+p*B0,p)[0]
rz=s.factor(rz0.subs(p,pz))
assert s.factor(pz-z*z*(3*v-2*z)/(2*a*v))==0
assert s.factor(rz+z**2*(z-2*v)**2/4)==0

# N = nu B = eta(T-v) nu, with eta fixed by the normalized z-column.
eta=s.factor(wz[0].subs(p,pz)*pv/((z-v)*pz))
assert s.factor(eta-v/(3*v-2*z))==0
# If p_z=0 via z=3v/2, N_z is nonzero, whatever the proposed eta0.
assert s.factor((wz[0].subs(p,pz)*pv-eta0*(z-v)*pz).subs(z,3*v/2)-9*v**3/(16*a))==0
wt,rt0=column(t,[z,v,0])
pt=s.solve(wt[0]*pz+wt[1]*pv-eta*(t-v)*p,p)[0]
rt=s.factor(rt0.subs(p,pt))
slope=s.factor((rz/pz-rv/pv)/(z-v))
intercept=s.factor(rv/pv-slope*v)
den=-3*t*v-v*z+2*z*z
eq=s.factor(wt[0]*pz+wt[1]*pv-eta*(t-v)*p)
res=s.factor(eq.subs(t,z*(2*z-v)/(3*v)))
num,df=s.fraction(res)
assert s.factor(num+2*z**3*(z-2*v)*(z+v)*(2*z-v)**2)==0
for z0,t0 in [(2*v,2*v),(-v,v),(v/2,0)]:
    assert s.factor((z*(2*z-v)/(3*v)).subs(z,z0)-t0)==0
expected=3*t*t*v*(t-z)**2*(t-v)/(4*den)
assert s.factor(rt-(slope*t+intercept)*pt-expected)==0
print("Exact nonzero distinct-tail obstruction to an affine D3/nu relation in the stated fixed N chart.")
