"""Isospectral time-dependent matrix damping and general vector tracking.
All stage executions and identities use exact arithmetic.
"""
from fractions import Fraction as F
from pathlib import Path
import importlib.util
import json
import sys
sys.dont_write_bytecode=True
from itertools import product

def load(name,filename):
    spec=importlib.util.spec_from_file_location(name,Path(__file__).with_name(filename))
    mod=importlib.util.module_from_spec(spec);spec.loader.exec_module(mod)
    return mod
picard=load("picard","polynomial-damping-picard.py")
compressed=load("compressed","picard-output-compression.py")
dot,mv=picard.dot,picard.mv
def add(x,y):return tuple(a+b for a,b in zip(x,y))
def sub(x,y):return tuple(a-b for a,b in zip(x,y))
def scale(a,x):return tuple(a*b for b in x)
def vlin(w,vecs,zero):
    return tuple(sum((a*v[j]for a,v in zip(w,vecs)),zero)for j in range(len(vecs[0]))) if vecs else ()
def step(entry,t,h,y,g,dg,residual,zero):
    """The actual explicit RK stage evaluations, residual already scaled by h."""
    A,b,c=entry
    slopes=[]
    for ci,row in zip(c,A):
        ti=t+h*ci
        Y=add(y,vlin(row,slopes,zero)) if slopes else y
        slopes.append(add(scale(h,dg(ti)),residual(ti,sub(Y,g(ti)))))
    return add(y,vlin(b,slopes,zero))
def run(entry,N,g,dg,residual,C):
    h=C(F(1,N));y=g(C(0))
    for n in range(N):
        y=step(entry,n*h,h,y,g,dg,residual,C(0))
    return sub(y,g(C(1)))

published=json.loads(Path(__file__).with_name("wso-panel.json").read_text())["6,4,3"]
A=[list(map(F,row))for row in published["A"]];b=list(map(F,published["b"]));c=list(map(F,published["c"]))
entry=A,b,c
q=[x-y*y/2 for x,y in zip(mv(A,c),c)]
def resolvent(z,v):
    u=[]
    for i,row in enumerate(A):u.append(v[i]+z*dot(row,u))
    return u
def split(x,y,v):
    return dot(b,resolvent(x,[a*d for a,d in zip(c,resolvent(y,v))]))
assert split(F(-1),F(-1,2),q)==-F(115,3456)
assert split(F(-1,2),F(-1),q)==-F(529,34560)
assert split(F(-1),F(-1,2),[F(1)]*6)==F(517,1920)
assert dot(b,resolvent(F(-1),resolvent(F(-1,2),q)))==0
# Verify ordinary WSO cancellation and the two amplification diagonals.
for v in (q,[a-x**3/3 for a,x in zip(mv(A,[x*x for x in c]),c)]):
    for _ in range(6):
        assert dot(b,v)==0
        v=mv(A,v)
R=lambda z:1+z*dot(b,resolvent(z,[F(1)]*6))
assert R(F(-1))==F(3,8) and R(F(-1,2))==F(233,384)
g=lambda t:(F(0),t*t/2)
dg=lambda t:(F(0),t)
Z=lambda t,e:(-e[0]+t*e[1]/2,-e[1]/2)
Zf=lambda t,e:Z(F(1),e)
for N in (1,2,4,8,16):
    got=run(entry,N,g,dg,Z,F)
    expect=(-F(23,864)*F(1,N)**3*(1-F(3,8)**N),F(0))
    assert got==expect and run(entry,N,g,dg,Zf,F)==(0,0)
    print("published isospectral",N,got[0],float(got[0]))
# Independently evaluate the homogeneous transfer at several (t,h),
# verifying the exact closed form and contraction.
zero=lambda t:(F(0),F(0))
for t,h in product((F(0),F(1,3),F(1)),(F(1,8),F(1,2),F(1))):
    col1=step(entry,t,h,(F(1),F(0)),zero,zero,Z,F(0))
    col2=step(entry,t,h,(F(0),F(1)),zero,zero,Z,F(0))
    assert col1==(F(3,8),0)
    assert col2==(F(89,384)*t+F(517,3840)*h,F(233,384))
    assert max(abs(col1[0])+abs(col2[0]),abs(col1[1])+abs(col2[1]))<=F(949,1280)<1

# Shared-origin tableaux, including terminal compression.
rational=picard.construct(5,1,[F(i,2)for i in range(-3,4)])
quadratic=compressed.construct(compressed.nodes+[compressed.R(F(-13,8)),compressed.R(F(3,2))])
def matrix_cases(entry,C):
    for k,N in product(range(2,6),(1,2,4,8)):
        for transpose in (False,True):
            g=lambda t: (t**k/C(k),C(0)) if transpose else (C(0),t**k/C(k))
            dg=lambda t: (t**(k-1),C(0)) if transpose else (C(0),t**(k-1))
            # Do not divide ANP by foreign Python int.
            def D(t,e):
                if transpose:return (-e[0],t*e[0]/C(2)-e[1]/C(2))
                return (-e[0]+t*e[1]/C(2),-e[1]/C(2))
            assert run(entry,N,g,dg,D,C)==(C(0),C(0))
    return 32
print("matrix tracking",matrix_cases(rational,F),matrix_cases(quadratic,compressed.R))

# Independent dense noncommuting three-state polynomial matrices,
# with arbitrary polynomial target in every component. No triangular
# decoupling or constant-eigenvalue assumption is used in this test.
B0=[[F(1),F(2),F(-1)],[-F(3),F(1),F(1)], [F(1),F(-2),F(0)]]
B1=[[F(-1),F(0),F(2)], [F(1),F(2),F(-2)], [F(0),F(1),F(3)]]
B2=[[F(1),F(1),F(-1)], [F(2),F(-1),F(1)], [F(-2),F(2),F(1)]]
assert mv(B0,mv(B1,[1,0,0]))!=mv(B1,mv(B0,[1,0,0]))
dense=picard.construct(5,2,[F(i-4,3)for i in range(8)])
count=0
for N,k in product((1,2,4),range(2,6)):
    g=lambda t:(t+t**k,t**(k-1)-t**2,F(2,3)*t**k+t**3)
    dg=lambda t:(1+k*t**(k-1),(k-1)*t**(k-2)-2*t,F(2*k,3)*t**(k-1)+3*t*t)
    residual=lambda t,e:add(add(mv(B0,e),scale(t,mv(B1,e))),scale(t*t,mv(B2,e)))
    assert run(dense,N,g,dg,residual,F)==(0,0,0)
    count+=1
print("dense three-state matrix tracking",count)

# Polynomial residual nonlinear in the error. Degree bound dp+r makes
# the previously certified linear-damping tableau formula applicable
# with interpolation budget increased from p+r to dp+r.
p=4; d=2; r=1; m=d*p+r
nonlinear=picard.construct(p,m-p,[F(i-m//2,2)for i in range(m+1)])
count=0
for N,k in product((1,2,4),range(2,p+1)):
    # Rational coefficients; includes both cross-coupling and quadratic
    # terms, and neither component's exact trajectory is trivial.
    g=lambda t:(t**k/2,t**(k-1)-t**3)
    dg=lambda t:(k*t**(k-1)/2,(k-1)*t**(k-2)-3*t*t)
    def residual(t,e):
        x,y=e
        return ((1+t)*x-y+(2-t)*x*y, x-(1+t)*y+t*x*x-y*y)
    assert run(nonlinear,N,g,dg,residual,F)==(0,0)
    count+=1
print("nonlinear tracking",count,"stages",len(nonlinear[0]))
