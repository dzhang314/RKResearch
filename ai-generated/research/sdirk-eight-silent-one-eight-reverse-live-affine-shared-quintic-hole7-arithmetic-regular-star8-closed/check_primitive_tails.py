"""Exact rear ratio interpolation and primitive reductions (all three shapes)."""
from flint import fmpq as Q, fmpq_mpoly_ctx, fmpq_poly

R=fmpq_mpoly_ctx.get(('T','xi','u'),ordering='lex')
T,xi,u=R.gens()
def at(F,idx,x):
    return sum(R.from_dict({tuple(0 if j==idx else e[j] for j in range(3)):q})*x**e[idx]
               for e,q in F.to_dict().items())
def transfer(P):
    return sum(R.from_dict({(0,e[1],e[2]):q})*(xi**(e[0]+1)/(e[0]+1)-xi**e[0])
               for e,q in P.to_dict().items())

k=1+2*u-u*u
star=(T-2)**2-2
assert [at(star,0,x) for x in (R.constant(1),1+u,3-u)]==[-R.constant(1),-k,-k]
assert 3*transfer(star)==xi**3-9*xi**2+18*xi-6

silent=(T-1)*(T-1-u)
L=xi*xi-4*xi+2
C=xi**3-6*xi**2+9*xi-3
assert 6*transfer(silent)==2*C-3*L*u
assert C==(xi-2)*L+1-xi

hr=-2+u+4*u*u-u**3
jr=2+3*u-12*u*u+4*u**3
p=-hr*(T-1-u)*(T-1-2*u)+2*k*hr*(T-1)*(T-1-2*u)+k*jr*(T-1)*(T-1-u)
assert [at(p,0,x) for x in (R.constant(1),1+u,1+2*u)]==[-2*u*u*hr,-2*u*u*k*hr,2*u*u*k*jr]
A=2*u*u*(u-1)-2*u*(u-2)*(2*u-1)*T+(u-2)*(u-1)**2*T*T
assert p == -2*u*u*A
assert at(transfer(A),2,R.constant(1))==xi*(xi-2)
assert at(transfer(A),2,R.constant(2))==8*(xi-1)
print('all three exact rear quadratic interpolants; star cubic, silent true linear gap, arithmetic cubics and its two fixed-gap specializations')
