"""Symbolic receipts for the masked/second-carrier ERK10 cubic-rank head."""
import sympy as s
p,q,y,x=s.symbols("p q y x")
d=3*p-2*q
rp=p**2/2
rq=q**2*d/(2*p)
bq=q**2*(q-p)/p**2
B=1-2*p/3
assert s.cancel(rq+p*bq-q*q/2)==0
assert s.cancel(rq+p*p*bq-q**3/3-B*rq)==0
assert s.cancel(bq*rp-p/d*(q-p)*rq)==0
ap=1-p**4/(4*rp)
aq=1+(p**3*bq-q**4/4)/rq
a1=s.factor((aq-ap)/(q-p)); a0=s.factor(ap-a1*p)
assert s.cancel(a0+(4*p**3-3*p*p*q-6*p+4*q)/(2*d))==0
assert s.cancel(a1-p*(p-q)/(2*d))==0
M=s.Matrix([[1,p,q],[2*p/3,p*p,q*q],[1-a0-a1*y,p**3,q**3],[-p/d*(y-p),rp,rq]])
sc=s.diag(2,3,4*d,2*p*d)
F=(sc*M).applyfunc(s.cancel)
W=s.Matrix([y*y,y**3,d*y**4,0])
f=[-5*p*q+3*p*y+4*q*q-3*q*y,p*q+3*p*y-2*q*q]
for rows,fac in zip(([0,1,2],[0,1,3]),f):
    assert s.expand(F[rows,:].det()-4*p*p*q*(p-q)*fac)==0
assert s.expand(F.row_join(W).det()+12*p**3*q*y*y*(y-p)*(p-q)*d*(y-q)**2)==0
assert s.expand(f[0]-f[1]-3*q*(2*q-2*p-y))==0
assert s.expand(f[1].subs(y,2*(q-p))-d*(q-2*p))==0
L=42*x**4-84*x**3+56*x*x-14*x+1
N=(x-1)*L
A=16*(29764896*x**4-33614784*x**3+12172160*x*x-1530620*x+52189)
C=-14882448*x**4+39131064*x**3-35017780*x*x+11615870*x-846647
assert s.expand(A*N+C*N.subs(x,2*x))==11623
assert s.expand(L-L.subs(x,1-x))==0
print("calibration; masked and ordinary minors; homogeneous elimination; full nonzero-Lobatto doubling: 11623")
