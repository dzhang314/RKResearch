"""Actual three-donor augmented quartic determinant, checked before division."""
from sympy import Matrix, Rational as Q, factor, symbols
s,t,w,Y=symbols("s t w Y")
ell=(4*s-6)/3
x=t*t*(3*s-2*t)/(2*s)
y=t*t*(t-s)/(s*s)
fs=-s*s/4
ft=-x/2
assert factor(x+s*y-t*t/2)==0
assert factor((1+ell/2)*x+s*s*y-t**3/3)==0
assert factor(s*s-(1+ell/2)*s)==s*s/3
assert factor((fs/s)/(ft/t)-s*s/(t*(3*s-2*t)))==0
k=s/(3*s-2*t)
assert factor(y*fs/ft-k*(t-s))==0
p0=s*s-2
p1=(x+s**3*y-t**4/4)/ft
P=p0+(p1-p0)*(Y-s)/(t-s)
M=Matrix([[1,s,t,w*w/2], [Q(2,3)*s,s*s,t*t,w**3/3],
          [k*(w-s)/2,fs,ft,0], [1+P.subs(Y,w)/2,s**3,t**3,w**4/4]])
det=factor(M.det(method="domain-ge"))
assert factor(det-s*s*t*w*w*(s-t)*(s-w)*(t-w)**2/(8*(3*s-2*t)))==0
tap=factor(M[:3,:3].det())
assert factor(tap+s*t*(s-t)*(s*t+3*s*w-2*t*t)/(6*(3*s-2*t)))==0
print("Original first-two taps, cardinal ratio, and true affine fourth reads checked")
print("Actual unnormalized augmented third determinant:",det)
print("Distinct from donor determinant; no division by donor pivot")
