"""Exact complementary dependent-defect cubic-bank elimination."""
from sympy import Matrix, symbols, cancel, factor
a,b,c,q=symbols('a b c q')
def eq(p,q):
    assert cancel(p-q)==0,(p,q)
def det(M):
    return factor(M.det(method='domain-ge'))
def sub(M,I,J=range(3)):
    return det(M.extract(I,J))
d=-a*a/2
th=-2+4*b/(3*a)
fb=-a*b*b/4
sf=(b*b-2*a*a)/a
# Two distinct first clocks, third clock new.
u=c*c*(3*b-2*c)/(2*a*b)
v=c*c*(c-b)/(b*b)
fc=d*u
k=b/(3*b-2*c)
s=-b*(b-c)/(a*(3*b-2*c))
eq(fb*v,k*(c-b)*fc)
eq(a**3*u+b**3*v-c**4/4-sf*fc,s*(c-b)*fc)
def D(q):
    return Matrix([[a,b,c,q*q/2],[a*a-th*d,b*b,c*c,q**3/3],
       [-k*(q-b)*d,fb,fc,0],
       [a**3-(sf+s*(q-b))*d,b**3,c**3,q**4/4]])
eq(det(D(q)),-a*a*b*b*c*q*q*(q-b)*(b-c)*(q-c)**2/(8*(3*b-2*c)))
eq(sub(D(0),[1,2,3]),-a*a*b**3*c**3*(b-c)/(4*(3*b-2*c)))
eq(sub(D(b),[1,2,3]),a*a*b**3*c*c*(b-c)/4)
eq(sub(D(c),[1,2,3]),a*a*b*b*c**3*(b-c)*(2*b-c)/(4*(3*b-2*c)))
def aug_A(M):
    return Matrix.hstack(M[:,:3],Matrix([-1,-2*a/3,0,-a*a/2]))
eq(det(aug_A(D(a))),a*a*b*b*c*(a-b)*(a-c)**2*(b-c)/(4*(3*b-2*c)))
print('distinct nonzero forward part: exact complete new/repeat minors',flush=True)
# First two distinct, then an immediate repeat of the first clock.
alpha=a*b/(3*b-2*a)
v=-2*a*(b-a)/(b*(3*b-2*a))
k=b/(3*b-2*a)
s=b*(a-b)/(a*(3*b-2*a))
eq(fb*v,k*(a-b)*d)
eq(a**3+b**3*v-a*a*alpha/2-sf*d,s*(a-b)*d)
def D(q):
    return Matrix([[a,b,0,q*q/2],[a*a-th*d,b*b,-th*alpha,q**3/3],
      [-k*(q-b)*d,fb,d-k*(q-b)*alpha,0],
      [a**3-(sf+s*(q-b))*d,b**3,-(sf+s*(q-b))*alpha,q**4/4]])
eq(det(D(q)),a*a*b**3*q*q*(q-a)**2*(a-b)*(q-b)/(4*(2*a-3*b)**2))
eq(sub(D(0),[1,2,3]),a**4*b**4*(a-b)/(2*(2*a-3*b)**2))
eq(sub(D(b),[1,2,3]),a**3*b**4*(a-b)/(2*(2*a-3*b)))
eq(det(aug_A(D(a))),0)
eq(sub(aug_A(D(a)),[1,2,3]),a**4*b**3*(a-2*b)*(a-b)/(2*(2*a-3*b)**2))
print('first-two distinct with a first-clock repeat: exact complete minors',flush=True)
# The first two nonzero old clocks already coincide.
fc=c*c*(2*c-3*a)/4
k=a/(3*a-2*c)
s=(c-a)/(3*a-2*c)
eq(-a*c*c*(c-a)/4,k*(c-a)*fc)
eq(a*a*c*c/2-c**4/4+a*fc,s*(c-a)*fc)
def D(q):
    h=-a+s*(q-a)
    return Matrix([[a,0,c,q*q/2],[a*a+2*d/3,2*a/3,c*c,q**3/3],
       [-k*(q-a)*d,d-k*(q-a)*a,fc,0],
       [a**3-h*d,-h*a,c**3,q**4/4]])
eq(det(D(q)),-a**3*c*q*q*(q-a)*(a-c)*(q-c)**2/(4*(3*a-2*c)))
eq(sub(D(0),[1,2,3]),-a**4*c**3*(a-c)/(2*(3*a-2*c)))
eq(sub(D(c),[1,2,3]),a**3*c**3*(a-c)*(2*a-c)/(2*(3*a-2*c)))
eq(det(aug_A(D(a))),0)
eq(sub(aug_A(D(a)),[1,2,3]),a**4*c*c*(a-c)/2)
print('first-two repeated: exact complete new/repeat minors',flush=True)
