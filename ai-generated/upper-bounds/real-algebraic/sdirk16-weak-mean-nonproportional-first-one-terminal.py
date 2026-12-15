#!/usr/bin/env python3
"""First-live-1 exclusion for nonproportional dependent weak means."""
from math import factorial, isqrt
from pathlib import Path
from runpy import run_path
import sympy as sp

assert __debug__
base=Path(__file__).resolve().parent
head=run_path(str(base/"sdirk16-triple-port.py"))
head["triple"].setup()
from witness import Ball,hull,integ,peval,replay_root

_, v, w, p3, gamma, _, _=replay_root(head["packet"]/"root.json")
p=hull([1-gamma*x for x in (v,w,p3)])
m=[integ(p,j)/gamma**j for j in range(7)]
zero,one=Ball.fromval(0),Ball.fromval(1)
det=head["det"]


def separate(a):
    assert not a.contains0()
    return a


def bisect(row):
    left,right=[row[0]],[row[-1]]
    while len(row)>1:
        row=[Ball((a.lo+b.lo)//2,(a.hi+b.hi+1)//2)
             for a,b in zip(row,row[1:])]
        left.append(row[0])
        right.append(row[-1])
    return left,right[::-1]


def cover(co,depth=55):
    n=len(co)-1
    separate(co[-1])
    for sign in (1,-1):
        row=[a*(sign**j*factorial(j)*factorial(n-j)) for j,a in enumerate(co)]
        stack=[(row,0,0)]
        while stack:
            row,k,d=stack.pop()
            if all(a.lo>0 for a in row) or all(a.hi<0 for a in row):
                continue
            if d==depth:
                assert k+1 < (1<<d)
                step=Ball.unit>>d
                t=Ball(k*step,(k+1)*step)
                yield sign*t/(one-t)
            else:
                stack.extend((child,2*k+i,d+1)
                             for i,child in enumerate(bisect(row)))


def quadratics(b,a,d):
    separate(d)
    e=a*a-4*b*d
    if e.hi<0:
        return []
    q=Ball(isqrt(max(e.lo,0)*Ball.unit),isqrt(e.hi*Ball.unit)+1)
    return [(-a-q)/(2*d),(-a+q)/(2*d)]


c,C,z=sp.symbols("c C z")


def evsym(x):
    return sp.Matrix([[x**i for i in range(4)]])


def musym(x):
    return sp.Matrix([[x**(i+1)/sp.Integer(i+1)-x**i for i in range(4)]])


rows=[musym(sp.S.One),musym(c),evsym(sp.S.One),evsym(c)]
n=[sp.factor(sp.Matrix.vstack(*[musym(z) if j==i else f
                                for j,f in enumerate(rows)]).det())
   for i in range(4)]
u=3*(c+C)-4
d=c*c*(3*C-c)
divisor=c*c*(z-c)*(z-1)*(c-1)**2/24
G,H=[sp.Poly(sp.cancel(f/divisor),c,C,z,domain=sp.ZZ).as_expr()
     for f in (n[0]*u*(z-1)+n[1]*(z-c)*d,n[3]*d+n[2]*u)]
assert (sp.degree(G,z),sp.degree(H,z),sp.degree(G,C),sp.degree(H,C))==(3,2,1,1)
Rz=sp.Poly(sp.resultant(G,H,C),z)
Rc=sp.Poly(sp.exquo(sp.resultant(G,H,z),(c-1)**4,c,C),c)
assert (Rz.degree(),Rc.degree())==(5,6)


def enclose(f,z0,c0,C0):
    return sum((int(v.p)*one/int(v.q))*z0**i*c0**j*C0**k
               for (i,j,k),v in sp.Poly(f,z,c,C).terms())


def coeffs(f,z0=zero,c0=zero,C0=zero):
    return [enclose(f.nth(i),z0,c0,C0) for i in range(f.degree()+1)]


def candidate_frames():
    r=isqrt(2*Ball.unit**2)
    assert r*r < 2*Ball.unit**2 < (r+1)**2
    r2=Ball(r,r+1)
    for a in (2-r2,2+r2):
        count=0
        for z0 in cover(coeffs(Rz,c0=a)):
            g0,g1=coeffs(sp.Poly(G,C),z0=z0,c0=a)
            h0,h1=coeffs(sp.Poly(H,C),z0=z0,c0=a)
            C0=-g0/g1 if not g1.contains0() else -h0/separate(h1)
            count+=1
            yield a,C0,z0
        assert count==3
        count=0
        for c0 in cover(coeffs(Rc,C0=a)):
            for z0 in quadratics(*coeffs(sp.Poly(H,z),c0=c0,C0=a)):
                if enclose(G,z0,c0,a).contains0():
                    count+=1
                    yield c0,a,z0
        assert count==4


# The terminal model is normalized so its first three moments are 1,T,T^2
# and its primitive moments are 1,T. Precompute its polynomial coefficients
# in T by solving the fixed matrix for the three right-hand sides.
moment_rows=[[m[i+j] for j in range(5)] for i in (0,1,2)] + [
    [m[i+j+1]/(j+1) for j in range(5)] for i in (0,1)]
denominator=separate(det(moment_rows))
rhs=[[one,zero,zero,one,zero],[zero,one,zero,zero,one],
     [zero,zero,one,zero,zero]]
model=[[det([[b[i] if k==j else moment_rows[i][k] for k in range(5)]
             for i in range(5)])/denominator for j in range(5)] for b in rhs]


def model_at(x):
    return [peval(K,x) for K in model]


def mu(x):
    return [x**(i+1)/(i+1)-x**i for i in range(4)]


def ev(x):
    return [x**i for i in range(4)]



def terminal_gates(y,z,c,ky,kz):
    """The two normalized terminal conditions; neither divides a model value."""
    Y,Z,T=map(model_at,(y,z,c))
    ry,rz,rc=(peval(p,c) for p in (Y,Z,T))
    missing=(y-c)*ky*rz-kz*((y-z)*ky*rc+(z-c)*ry)
    V=[(z-c)*kz*a-(y-c)*ky*b for a,b in zip(Y,Z)]
    T,V=T[::-1],V[::-1]
    other=det([T+[zero],[zero]+T,V+[zero],[zero]+V])
    return missing,other


if __name__ == "__main__":
    count=0
    for c0,C0,z0 in candidate_frames():
        for a in (c0,c0-one,C0-one,c0-C0,z0-one,z0-c0,z0-C0,3*C0-c0):
            separate(a)
        basis=[mu(one),mu(c0),ev(one),ev(c0)]
        d0=separate(det(basis))
        n1=det([basis[0],mu(z0),basis[2],basis[3]])
        ky=separate((3*(c0+C0)-4)/(c0*c0*(3*C0-c0)))
        kz=-n1*(one-c0)/(d0*(z0-one))

        term_c,term_other=map(separate,terminal_gates(one,z0,c0,ky,kz))
        assert all(min(abs(v.lo),abs(v.hi))>Ball.unit for v in (term_c,term_other))
        print("Missing/other/second:",*[head["enclose"](a,9) for a in (c0,C0,z0)],
              "terminal gates:",head["enclose"](term_c,9),head["enclose"](term_other,9))
        count+=1
    assert count==14
    print("First-live-1 generic singleton branch: all fourteen terminal fibers excluded.")
