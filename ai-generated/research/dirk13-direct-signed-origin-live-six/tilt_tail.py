#!/usr/bin/env python3
"""Exact frozen weighted-tail linear obstruction at the first three proper columns."""
from itertools import permutations
from tilt_ten import I,F,val,dot,weightboxes,data,Q,pc,vg,imom

def refine(lo,hi,n=62):
    w=I(lo,hi)
    for _ in range(n):
        m=(w.lo+w.hi)/2;s=val(Q,I(m)).sign()
        if not s: break
        if s==val(Q,I(w.lo)).sign():w=I(m,w.hi)
        else:w=I(w.lo,m)
    return w

# The proper anchor is already in the ten-row bank. The terminal
# comes after every proper weighted row.
ws=[refine(*b) for i,b in enumerate(weightboxes) if i!=1]
Qp=[j*a for j,a in enumerate(Q)][1:]
qb=[val(Q,x) for x in pc]
sc=[g*x**3*b for g,x,b in zip(vg,pc,qb)]
mu10=sum(sc)/11440
assert mu10.sign()
print("Exact nonzero scalar moment g·c^10 forces the first nested g adjoint to be affine.")
L=[x.x for x in data['va']]
gam=data['gam'].x
def signed_b_g(w):
    Qd=val(Qp,w)
    b=(10+13*gam)/(147*val(L,w)*(w-1)*Qd)
    # Two already-paid scalar sums permit this cancellation-safe
    # version of the XQ cardinal formula at w != 0.
    g=-sum(t/(x-w) for t,x in zip(sc,pc))/(w**3*Qd)
    assert b.sign() and g.sign()
    return b,g
bg=[signed_b_g(w) for w in ws]
ds=[g/b for b,g in bg]
ys=[1-w for w in ws]
assert all(y.sign() and d.sign() for y,d in zip(ys,ds))
assert all((y-z).sign() for i,y in enumerate(ys) for z in ys[:i])

def aff(x0,x1,z0,z1,z):
    return z0+(z-z0)*(x1-x0)/(z1-z0)
misses=[]
for i,j,k in permutations(range(6),3):
    xi,xj,xk=[ys[a] for a in (i,j,k)]
    di,dj,dk=[ds[a] for a in (i,j,k)]
    sig=xi**3/(6*di)
    p1i=xi**4/(4*di)
    r1i=xi/2
    y2=[xi,xj]
    col2=imom(y2,[xj**2/2,xj**3/3+sig*dj])
    p1j=(dot(col2,[y**3 for y in y2])-xj**4/4)/dj
    r1j=dot(col2,[di,dj])/dj
    p1k=aff(p1i,p1j,xi,xj,xk)
    r1k=aff(r1i,r1j,xi,xj,xk)
    y3=[xi,xj,xk]
    col3=imom(y3,[xk**2/2,xk**3/3+sig*dk,xk**4/4+dk*p1k])
    defect=dot(col3,[di,dj,dk])-dk*r1k
    assert defect.sign(), (i,j,k)
    misses.append(min(abs(defect.lo),abs(defect.hi)))
assert len(misses)==120
assert min(misses)>F(1,10**13)
print("All 120 ordered proper triples fail the exact third-column affine g read; all 720 tails excluded.")
