"""Exact projective third-row stamps. The signed starting coordinate is a homogeneous coordinate, not a denominator."""
import sympy as s
from pathlib import Path
import json
u,w,g=s.symbols('u w g');S=s.factor;oo=s.S.One;zz=s.S.Zero;half=s.Rational(1,2);beta=1+2*u-u**2;k=4*u-beta*(2-u);a=2*u*(3*u-2)/k
h=[zz,u,2*u,w];c=[1+x for x in h];earD=[half,half*beta,half+2*u-2*u**2+a*u]
B=s.Matrix([[2*u**2-w*u,8*u**2-u*a-2*w*u],[w*u-beta*(earD[1]-half),2*w*u-beta*(earD[2]-half)]])
b0=-w*(1+2*w-w**2-beta)/2
D=S(B.det());p1=S(-B[0,1]*b0);p2=S(B[0,0]*b0);p0=S(w*D-p1-p2)
nn=[[],[u],[2*u-a,a],[p0,p1,p2]];z=[oo,oo,oo,D]
def add(a,b):return [S(q+r) for q,r in zip(a,b)]
def sub(a,b):return [S(q-r) for q,r in zip(a,b)]
def scale(a,b):return [S(q*b) for q in a]
def H(a):return [S(q*t) for q,t in zip(h,a)]
def C(a):return [S(q*t) for q,t in zip(c,a)]
def N(v):return [S(sum((a*b for a,b in zip(row,v)),zz))for row in nn]
def A(v):return add(N(v),v)
def R(v):return sub(sub(C(A(v)),A(C(v))),A(A(v)))
cs=C(z);delta=sub(A(cs),scale(C(cs),half));R4=s.Matrix([R(q) for q in [z,cs,C(cs),N(N(z))]]).T
core=R4[:3,:3];assert S(core.det())==-2*u**3;inv=core.inv().applyfunc(S)
def strip(v):return S(v[3]-(R4[3,:3]*(inv*s.Matrix(v[:3])).applyfunc(S))[0])
pivot=strip(R4[:,3]);E=S(pivot/(w*(w-u)*(w-2*u)))
assert not E.has(w)
def stamp(v):return S(strip(v)/pivot)
t=S(stamp(N(N(delta))));tc=s.Poly(t,w);assert tc.degree()==2 and S(tc.nth(1)+2*(u+1)*tc.nth(2))==0
kpol=u**3-4*u*u-u+2;assert S(tc.nth(2)+(3*u-2)*kpol/(2*u**3*(u-2)*(u-1)**2))==0
assert S(E)==S(-u**6*(u-2)*(u-1)**2/kpol**2)
detpoly=s.factor((D/(u**3/kpol)));assert s.degree(detpoly,w)==1
u5=u**5-9*u**4+14*u**3+16*u**2-6*u-4;u3=2*u**3-8*u*u+u+2;u2=4*u**2+u-2
assert S(p2/(-w*(w-2*u)*(w-u)*(u+w-2)*u/2))==1
assert [S(detpoly.subs(w,t)/v) for t,v in [(0,-(u-2)*(u**2-2*u-1)*u2),(u,(u-1)*u5),(2*u,kpol*u3),(2-u,-u**3*(u-2)*(u-1)**2)]]==[1]*4
# For equal shifts 0,u,2u the original normalized row exactly duplicates the corresponding earlier stage.
for s0,q in [(0,[0,0,0]),(u,[u,0,0]),(2*u,[2*u-a,a,0])]:assert all(S((b/D).subs(w,s0)-c)==0 for b,c in zip([p0,p1,p2],q))
swap=2*(u+1)-w
def diff(e):return S((e-e.subs(w,swap))/(w-swap))
mm=[];vv=z
for i in range(5):mm.append(diff(stamp(vv)));vv=C(vv)
f=S(mm[0]/((u-2)**2*(u**2-4*u+2)));assert S(f+kpol/(u**3*(u-2)*(u-1)**2))==0
ks=[(u-2)**2*(u**2-4*u+2),(u-2)*(u-1)*(u**2-3*u+1),2*u*(u-2)*(u-1)**2,6*u**2*(u-1)**2,24*u**4]
assert all(S(a-f*b)==0 for a,b in zip(mm,ks))
L=s.Poly(sum(t*a*g**i for i,(t,a)in enumerate(zip([1,-20,90,-140,70],ks))),g,u)
# Ordinary-only square stamp: use conceptual z=1, so homogeneously scaled delta^2 on the new row equals physical delta^2/D.
sq=[d*d for d in delta[:3]]+[S(delta[3]**2/D)];sqdiff=diff(stamp(sq));rad=u**8-8*u**7+21*u**6-6*u**5-41*u**4+4*u**3+26*u**2-2*u-4
numer=u*(u-2)*u2*(2*u**5-10*u**4+5*u**3+24*u**2-6*u-6)
s0=S(sqdiff/(w*swap*rad-numer));qq=s.factor(s0.as_numer_denom()[0]);assert S(qq-(u-2)*(u**2-2*u-1))==0 and S(s0*detpoly*detpoly.subs(w,swap)/qq) in [oo,-oo]
print('projective two-equation null line, Cramer no-common-zero guard, all three duplicated-clock rows, and initial R4 minor checked')
print('nonzero fourth extension, true N-squared-defect quadratic forces shift sum 2(u+1), even at zero signed starting coordinate')
print('all five antisymmetric monomial moments independent of the unknown third-clock product; signed/ordinary Legendre relation bidegree (4,4)')
print('ordinary square stamp fixes third-shift product, with primitive numerator factor',str(qq))
def terms():return {tuple(i):int(h) for i,h in L.terms()}
