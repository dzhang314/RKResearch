"""Exact grade/degree dispatcher and rational interpolation fixtures, not candidate tableaux."""
from fractions import Fraction as F
from itertools import product
from math import prod
valid=set()
for m,n,d,z0,zt,r in product(range(8),range(5),range(5),range(2),range(2),range(8)):
    if d+m>7 or d+n>4: continue
    N=16+z0+zt
    if max(2*n+r-(N-12),n+m+r-(N-9),2*m+r-(N-5))>0: continue
    # r = degree of the nonzero polynomial R.  A rational numerator cannot have
    # more distinct aligned nodes than its degree; when m=0 it has none.
    if m<z0+zt: continue
    if zt:
        assert m<=6 and n<=3
        case='aligned third measured site'
    elif m<=5:
        assert n<=2
        case='extra linear factor'
    else:
        assert m==6 and z0==1 and r==0 and d<=1 and n<=2
        case='aligned origin and sextic'
    valid.add(case)
assert len(valid)==3

s=F(2,3);t=F(1,2)
rough=[F(1,5),F(2,5),s]+[F(2)+F(j,7)for j in range(13)]
assert len(set(rough))==16 and t not in rough and F(0) not in rough
def gp(x,grid):
    return prod((x-v for v in grid if v!=x),start=F(1))
def fixture(mode,p,q,d):
    z=[v for v in (F(0),t)if p(v)==0]
    curve=rough+z
    marks={x:p(x)/q(x)for x in rough}
    assert all(marks.values()) and p(s)
    b0,bs,bt=F(5,11),F(-4,3),F(2,7)
    b=[d(x)*q(x)**2/(p(x)*gp(x,rough))for x in rough]
    for j in range(11):
        assert sum(w*marks[x]*x**j for x,w in zip(rough,b))==0
    for j in range(8):
        assert sum(w*marks[x]**2*x**j for x,w in zip(rough,b))==0
    # The fixtures for the cardinal rows take R=1 (all three obey the degree bounds).
    row={x:q(x)**2/gp(x,curve)for x in curve}
    for power,g in [(0,10),(1,7),(2,3)]:
        for j in range(g+1):
            assert sum(row[x]*(p(x)/q(x))**power*x**j for x in curve)==0
    # First-six coordinates and the two continuous evaluations.
    def P(x):return x*(x-s)
    def J(x):return x**3/3-s*x*x/2
    x1,x2=rough[:2];z1,z2=marks[x1],marks[x2]
    def Q(x):return (x-s)*((-x1/z1)*(x2-x)/(x2-x1)+(-x2/z2)*(x-x1)/(x2-x1))
    c=[F(0),x1,x1,x2,s,s];f=[F(0),F(7),z1,z2,marks[s],F(0)]
    h=[F(0),F(2),F(0),F(0),F(0),F(0)];a=-(P(c[1])+Q(c[1])*f[1])/h[1]
    assert all(P(x)+Q(x)*v+a*j==0 for x,v,j in zip(c,f,h))
    sites=rough+[F(0),s,t];weights=b+[b0,bs,bt]
    if mode=='aligned':
        K=p
        sig=[w*marks[x]*q(x)for x,w in zip(rough,b)]+[0,0,0]
    elif mode=='factor':
        K=lambda x:(x-t)*p(x)
        sig=[w*marks[x]*(x-t)*q(x)for x,w in zip(rough,b)]+[0,0,0]
    else:
        # Fixture P=X (X**5+1), so the evaluation at zero is defined without division.
        K=lambda x:(x-t)*(x**5+1)
        sig=[row[x]*d(x)*(x-t)for x in rough]+[row[F(0)]*d(F(0))*(-t),0,0]
    diff=[w*K(x)-o for x,w,o in zip(sites,weights,sig)]
    assert all(v==0 for v in diff[:16]) and diff[-1]==0
    assert sum(v*J(x)for x,v in zip(sites,diff))==bs*K(s)*(-s**3/6)!=0
fixture('aligned',lambda x:x*(x-t)*(x**4+1),lambda x:x**3+2,lambda x:1+x)
fixture('factor',lambda x:x**5+1,lambda x:x**2+1,lambda x:1+x)
fixture('sextic',lambda x:x*(x**5+1),lambda x:x**2+1,lambda x:1+x)
print('all candidate cardinal degrees give exactly three cases: aligned third site; numerator degree at most five; sextic with aligned origin and constant R')
print('exact rational fixtures in each case: all cardinal moment counts 11, 8 and 4 verified; prefix-null input and nonzero single measured contribution verified')
