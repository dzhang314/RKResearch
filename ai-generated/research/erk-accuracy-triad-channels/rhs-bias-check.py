"""Exact scalar transfer controls; no simulation or floating-point claim."""
from fractions import Fraction as F
from math import factorial, sqrt

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))
def mv(A,v):
    return [dot(r,v) for r in A]
def row(r,A):
    return [dot(r,col) for col in zip(*A)]
def gain(A,b,z):
    term=b
    g=list(b)
    for _ in range(len(b)-1):
        term=[z*x for x in row(term,A)]
        g=[x+y for x,y in zip(g,term)]
    return g
def solve(A,b,y,h,lam,err,centered):
    k=[]
    f0=lam*y
    for a,d in zip(A,err):
        if centered:
            stage=y+h*(sum(a)*f0+dot(a,[x-f0 for x in k]))
        else:
            stage=y+h*dot(a,k)
        k.append(lam*stage+d)
    if centered:
        return y+h*(sum(b)*f0+dot(b,[x-f0 for x in k]))
    return y+h*dot(b,k)

rks=[
 ("classical RK4", [[0,0,0,0],[F(1,2),0,0,0],[0,F(1,2),0,0],[0,0,1,0]],
  [F(1,6),F(1,3),F(1,3),F(1,6)]),
 ("3/8",[[0,0,0,0],[F(1,3),0,0,0],[F(-1,3),1,0,0],[1,-1,1,0]],
  [F(1,8),F(3,8),F(3,8),F(1,8)])]
checks=0
for label,A,b in rks:
    A=[[F(x) for x in a] for a in A]
    c=mv(A,[1]*4)
    for m in range(4):
        v=[x**m for x in c]
        for k in range(4-m):
            assert dot(b,v)==F(factorial(m),factorial(k+m+1))
            v=mv(A,v); checks+=1
    for z in [F(0),F(-5,2),F(3,7),F(-1,3),F(2)]:
        g=gain(A,b,z)
        R=sum(z**k/F(factorial(k)) for k in range(5))
        assert 1+z*sum(g)==R
        assert sum(g)==sum(z**k/F(factorial(k+1)) for k in range(4))
        assert dot(g,c)==sum(z**k/F(factorial(k+2)) for k in range(3))
        checks+=3
        for h in [F(1,2),F(5,7)]:
            lam=z/h
            y=F(7,5)
            plain=solve(A,b,y,h,lam,[0]*4,False)
            for bias in [[1]*4,c,[x*x for x in c],[F(2),F(-1),F(-2),F(1)]]:
                expected=h*dot(g,bias)
                assert solve(A,b,y,h,lam,bias,False)-plain==expected
                assert solve(A,b,y,h,lam,bias,True)-plain==expected
                checks+=2
    z=F(-5,2); g=gain(A,b,z)
    g2=dot(g,[x*x for x in c])
    energy=sum((v-sum(g)/4)**2 for v in g)
    assert g2==({"classical RK4":F(49,192),"3/8":F(61,288)}[label])
    print(label, "constant",sum(g),"affine",dot(g,c),"quadratic",g2,
          "zero-mean squared gain",energy,"gain",f"{sqrt(energy):.9f}")
print(checks,"exact checks passed")

# Spatial negative control: first-order upwind discretization, with
# a prescribed stage-clock forcing bias at the inflow cell. Verify
# exact forward stage substitution against the polynomial derivatives.
from math import comb

def upwind(v, nu):
    return [nu*((v[i-1] if i else 0)-v[i]) for i in range(len(v))]

def spatial_replay(A, b, c, nu, degree, cells):
    stages=[]
    for i, a in enumerate(A):
        previous=[sum(a[j]*stages[j][k] for j in range(i)) for k in range(cells)]
        v=upwind(previous, nu)
        v[0]+=c[i]**degree
        stages.append(v)
    return [dot(b,[v[k] for v in stages]) for k in range(cells)]

def spatial_derivatives(A,b,c,nu,degree,cells):
    v=[x**degree for x in c]
    coefs=[]
    for _ in b:
        coefs.append(dot(b,v))
        v=mv(A,v)
    return [sum(coefs[j]*comb(j,k)*(-nu)**(j-k)*nu**k
                for j in range(k,len(b))) for k in range(cells)]

spatial_checks=0
for nu in [F(0),F(1,8),F(1),F(2),F(5,2)]:
    for cells in [1,2,3,5]:
        for degree in range(4):
            results=[]
            for label,A,b in rks:
                c=mv(A,[1]*4)
                out=spatial_replay(A,b,c,nu,degree,cells)
                assert out==spatial_derivatives(A,b,c,nu,degree,cells)
                spatial_checks+=1
                results.append(out)
                if nu==2 and cells==5 and degree==2:
                    expected={"classical RK4":[F(1,4),0,F(1,12),0,0],
                              "3/8":[F(2,9),F(1,18),F(1,18),0,0]}[label]
                    assert out==expected
                    spatial_checks+=1
                    print(label,"spatial inflow quadratic",out)
            if degree<=1:
                assert results[0]==results[1]
                spatial_checks+=1
print(spatial_checks,"exact spatial checks passed")

# Variable damping: direct stages versus independent chronological path
# formula. The path sum applies also when clocks coincide.
from itertools import combinations
from math import prod

def tracking(A,b,h,samples,m):
    c=mv(A,[1]*len(b))
    slopes=[]
    for i, a in enumerate(A):
        Y=h*dot(a,slopes)
        t=h*c[i]
        slopes.append(samples[i]*(Y-t**m)+m*t**(m-1))
    return h*dot(b,slopes)-h**m

def tracking_paths(A,b,h,samples,m):
    c=mv(A,[1]*len(b))
    d=[m*x-y**m for x,y in zip(mv(A,[z**(m-1) for z in c]),c)]
    return h**m*sum(b[path[-1]]*d[path[0]]*
        prod(h*samples[i] for i in path)*
        prod(A[j][i] for i,j in zip(path,path[1:]))
        for k in range(1,len(b)+1) for path in combinations(range(len(b)),k))

wsA=[[0,0,0],[F(1,2),0,0],[1,0,0]]
wsb=[F(-1,2),2,F(-1,2)]
tracking_checks=0
for _,A,b in rks+[("weak stage order control",wsA,wsb)]:
    c=mv(A,[1]*len(b))
    for h in [F(1),F(1,2),F(2,7)]:
        for m in range(2,5 if len(b)==4 else 3):
            for lam in [lambda t:F(-2),lambda t:-1-t,
                        lambda t:-1-t*t,lambda t:-2/(1+t*t)]:
                samples=[lam(h*x) for x in c]
                assert tracking(A,b,h,samples,m)==tracking_paths(A,b,h,samples,m)
                tracking_checks+=1
for h in [F(1),F(1,2),F(2,7)]:
    c=mv(wsA,[1]*3)
    assert tracking(wsA,wsb,h,[-2]*3,2)==0
    assert tracking(wsA,wsb,h,[-1-h*x for x in c],2)==-h**4/4
    assert tracking(wsA,wsb,h,[(-1-x)/h for x in c],2)==-h**2/4
    tracking_checks+=3
# Independent homogeneous response at h=1 and lambda=-1-t.
ks=[]
for a,x in zip(wsA,c):
    ks.append((-1-x)*(1+dot(a,ks)))
assert 1+dot(wsb,ks)==0
tracking_checks+=1
print(tracking_checks,"exact variable damping checks passed")

# Universal obstruction: evaluate the endpoint-error polynomial at
# an auxiliary sample vector that kills every stage at state zero.
# The actual strictly negative examples are taken separately.
def dirk_track(A,b,samples,m,homogeneous=False):
    A=[[F(x) for x in row] for row in A]
    b=list(map(F,b)); samples=list(map(F,samples))
    c=mv(A,[1]*len(b))
    stages=[]
    for i in range(len(b)):
        x=samples[i]
        z=(1 if homogeneous else 0)+dot(A[i],stages)
        rhs=x*z if homogeneous else x*(z-c[i]**m)+m*c[i]**(m-1)
        stages.append(rhs/(1-x*A[i][i]))
    return (1 if homogeneous else -1)+dot(b,stages)

marker_checks=0
for _,A,b in rks+[("weak stage order control",wsA,wsb)]:
    A=[[F(x) for x in row] for row in A]
    c=mv(A,[1]*len(b))
    for m in range(2,7):
        marker=[m/x if x else F(0) for x in c]
        assert dirk_track(A,b,marker,m)==-1
        marker_checks+=1
        witnesses=0
        for k in range(len(b)+1):
            # The restriction of the endpoint polynomial to this
            # line has degree at most s, and is nonzero at theta=1.
            samples=[-F(1,16)+F(k,100000)*(x+F(1,16)) for x in marker]
            assert all(x<0 for x in samples)
            assert abs(dirk_track(A,b,samples,m,True))<1
            witnesses+=dirk_track(A,b,samples,m)!=0
            marker_checks+=2
        assert witnesses>0
        marker_checks+=1

trapA=[[0,0],[F(1,2),F(1,2)]]
trapb=[F(1,2)]*2
sdA=[[F(1,3),0],[F(1,3),F(1,3)]]
sdb=[F(1,2)]*2
for A,b in (trapA,trapb),(sdA,sdb):
    c=mv(A,[1]*2)
    assert sum(b)==1 and dot(b,c)==F(1,2)
    assert any(x==2*A[i][i] and x!=0 for i,x in enumerate(c))
    marker_checks+=2
    samples=[-1-x*x for x in c]
    expected=(0,F(-77,555))[A is sdA]
    assert dirk_track(A,b,samples,2)==expected
    marker_checks+=1
    if A is sdA:
        assert dirk_track(A,b,samples,2,True)==F(707,2960)
        marker_checks+=1
    else:
        for x in [F(-1,16),F(-1),F(-4),F(-100)]:
            assert dirk_track(A,b,[F(-3),x],2)==0
            marker_checks+=1
A,b=rks[0][1:]
c=mv(A,[1]*4)
samples=[-1-x*x for x in c]
assert dirk_track(A,b,samples,2)==F(5,48)
assert dirk_track(A,b,samples,2,True)==F(7,24)
marker_checks+=2
print(marker_checks,"exact universal tracking and implicit checks passed")
