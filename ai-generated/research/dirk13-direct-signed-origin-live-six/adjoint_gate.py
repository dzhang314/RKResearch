#!/usr/bin/env python3
"""Exact sign tests for the frozen and tuned first-five reverse cubic gate."""
from math import prod
from extension import (F,I,ib,ev,ieval,icoeff,icard,imom,ipoly_mul,idot,
                       Ra,Sa,M0,ir0,ir1,quadratic,ghost,amp,p,q)
from replay import X,q as scalar_q,U

anchor=I(F(42495652255214371103759634,10**26),
         F(42495652255214371103759635,10**26))
assert scalar_q.subs(X,anchor.lo)*scalar_q.subs(X,anchor.hi)<0
Ucoef=[I(F(c)) for c in reversed(U.as_poly(X).all_coeffs())]
Qcoef=[I(F(c)) for c in reversed(scalar_q.as_poly(X).all_coeffs())]
Jcoef=[I(0)]+[u*anchor**i for i,u in enumerate(Ucoef)]
J=lambda t:ev(Jcoef,t)
dd=icoeff(ghost[:5],[J(z)/h for z,h in zip(ghost[:5],amp[:5])])[-1]
assert dd.inside(F(-6893,1000),F(-6892,1000))
print("Frozen five-ghost divided difference in (-6.893,-6.892): no completion of that prefix.")

# Refine its same fourth root without narrowing any assumption on the
# tableau: the explicit plus radical lies in the earlier sign bracket.
bc,cc=ib(quadratic[(1,)]),ib(quadratic[(0,)])
z4=(-bc+(bc*bc-4*cc).sqrt())/2
assert z4.inside(ghost[3].lo,ghost[3].hi)
hn4=-ieval(p,z4)/ieval(q,z4)
g4=ghost[:3]+[z4]
h4=amp[:3]+[hn4]
Ps=icoeff(g4,[J(z)/h for z,h in zip(g4,h4)])
s5=[*g4[:2],I(1),*g4[2:]]
hs=[*h4[:2],I(0),*h4[2:]]
def tuned(z,details=False):
    at0=imom(s5,ir0(z)); at1=imom(s5,ir1(z))
    null=imom(s5,[-z**i for i in range(1,6)])
    diff=[h*(x-z) for h,x in zip(hs,s5)]
    ell=idot(diff,null)
    R=ieval(Ra,z); S=ieval(Sa,z)
    C0=S-z*R-idot(diff,at0)
    C1=-idot(diff,at1)
    a,b=ev(Ps,z),J(z)
    F0=a*ell*(b*(idot(hs,at0)-R)+a*idot(hs,at1))
    F1=(b*C0+a*C1)*(a*idot(hs,null)+b)
    if not details:return F0+F1
    k=a/b
    lam=(C0+C1*k)/ell
    ap=[u+k*v+lam*w for u,v,w in zip(at0,at1,null)]+[lam]
    return k,ell,ap

z5=I(F(25465798728,10**12),F(25465798729,10**12))
assert tuned(I(z5.lo)).sign()*tuned(I(z5.hi)).sign()==-1
assert J(z5).sign() and ev(Ps,z5).sign()
k5,ell,ap5=tuned(z5,True)
assert k5.inside(-187,-185) and ell.inside(F(-33,100),F(-30,100))
g5=g4+[z5]
h5=h4+[1/k5]
H5=icoeff(g5,h5)
assert H5[0].inside(F(-16,100),F(-15,100))
assert ev(H5,I(1)).sign()
print("Tuned fifth clock in (0.025465798728,0.025465798729) pays the cubic fit exactly.")

# The prescribed first five are exact roots of J-H P3, so this
# polynomial's quotient by their monic hull is a genuine quadratic.
# Only the leading coefficients of division are used here; a small
# interval remainder would not be a proof of vanishing.
poly=[a-b for a,b in zip(Jcoef,ipoly_mul(H5,Ps))]
den=[I(1)]
for z in g5:den=ipoly_mul(den,[-z,I(1)])
qt=[I(0),I(0),I(0)]
for i in range(2,-1,-1):
    qt[i]=poly[5+i]
    for j,v in enumerate(den):poly[j+i]-=qt[i]*v
dis=qt[1]*qt[1]-4*qt[0]*qt[2]
assert dis.sign()>0 and qt[2].sign()
s=dis.sqrt()
zr=[(-qt[1]+sgn*s)/(2*qt[2]) for sgn in (1,-1)]
zr.sort(key=lambda a:a.lo)
assert zr[0].inside(F(604,1000),F(606,1000))
assert zr[1].inside(F(1141,1000),F(1142,1000))
allghost=g5+zr
amplitudes=h5+[ev(H5,z) for z in zr]
assert all(z.sign() for z in allghost)
assert all((a-b).sign() for i,a in enumerate(allghost) for b in allghost[:i])
assert all(h.sign() for h in amplitudes)
print("Two further distinct real clocks from the exact residual quadratic; all cubic-fit ghost guards pass.")

# The separate genuine reverse adjoint at the terminal is zero.
# Consequently the scalar polynomial X Q7 vanishes on every
# weighted coordinate where the adjoint may be nonzero.
pg=[anchor*z for z in allghost]
gg=[1/(h*prod((z-w for j,w in enumerate(allghost) if j!=i)))
    for i,(z,h) in enumerate(zip(allghost,amplitudes))]
m6=sum(g*z*ev(Qcoef,z) for g,z in zip(gg,pg))
assert m6.inside(-63,-62)
print("Tuned branch still fails the independent scalar cubic-adjoint X Q7 test:",
      "positive." if m6.sign()>0 else "negative.")
