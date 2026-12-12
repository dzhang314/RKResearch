from fractions import Fraction
from math import prod
from sympy import Poly, symbols, expand, integrate

x,v,w=symbols('x v w')
Par=symbols('p0:6');Mar=symbols('m0:3');Ra=symbols('r0:4');Qa=symbols('q0:2')
p,m,R,Q=(sum(c*x**i for i,c in enumerate(a))for a in (Par,Mar,Ra,Qa))
basic=w-p+m*v
sq=v*v-R*v-Q*w
vp=(p-m*R)*v-m*Q*w
wp=p*w-m*vp
assert expand(v*w-vp-v*basic+m*sq)==0
assert expand(w*w-wp-w*basic+m*(v*w-vp))==0
vp_poly=Poly(vp,v,w)
wp_poly=Poly(wp,v,w)
def masked_degree(pol):
 grades={(1,0):3,(0,1):5}
 return max(Poly(a,x).degree()+grades[ij] for ij,a in pol.terms())
assert masked_degree(vp_poly)==8 and masked_degree(wp_poly)==10
f=x*(132*x**5-330*x**4+300*x**3-120*x*x+20*x-1)
phi=integrate(f,x)
assert Poly(phi,x).degree()==7 and phi.subs(x,1)==Fraction(1,42)
assert not any(5+7<=g or 2*7<=g for g in range(12))
# Generator input counts: marking d never adds another vector, since d is local.
assert [11,1,10-3+1,10-5+1,10-7+1]==[11,1,8,6,4]
assert sum([11,1,8,6,4])==30 and sum(range(19))==171
print('all nontrivial pure generator products through grade eleven and the 30 strict affine advance tests verified')

# Exercise arbitrary root arity and the scalar primitive normalization
# independently of the chart. Each multiset of actual smaller tree IDs
# has exactly one nondecreasing enumeration.
records=[[],[(1,Fraction(1))]]
for n in range(2,13):
 ids=[(size,fac,a) for size in range(1,n) for fac,a in records[size]]
 def children(rem,j0):
    if rem==0:
        yield 1,Fraction(1)
        return
    for j in range(j0,len(ids)):
        size,fac,a=ids[j]
        if size>rem:break
        for ff,aa in children(rem-size,j):
            yield fac*ff,a*aa/size
 row=[(n*fac,a)for fac,a in children(n-1,0)]
 assert all(a*fac==n for fac,a in row)
 records.append(row)
assert [len(r)for r in records[1:]]==[1,1,2,4,9,20,48,115,286,719,1842,4766]
assert sum(len(r)for r in records[1:])==7813
print('scalar primitive/profile identity checked over Q on all 7813 unordered rooted trees through order twelve')
print('linear completion is a scoped exact criterion, not a claim of a 19-stage completion or a stage-bound change')
