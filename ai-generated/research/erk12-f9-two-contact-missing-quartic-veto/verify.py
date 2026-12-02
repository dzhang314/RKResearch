"""Original residuals in the four chronological deficient-quartic cases."""
from sympy import QQ, factor, resultant
from sympy.polys.fields import field

F,s,t,r,f,v=field('s t r f v',QQ)
o,z=F(1),F(0)
ss,tt,rr,ff,vv=map(lambda k:k.as_expr(),[s,t,r,f,v])
cross=lambda a,b,k:b*a.diff(k)-a*b.diff(k)
def values(s,t,p,q):
    return (t*p-q)/(s*(t-s)),(q-s*p)/(t*(t-s))
def ip(y,a,b):
    return (a*(t-y)+b*(y-s))/(t-s)
def az(x,y,w):
    return factor(x.as_expr().subs(y.as_expr(),0)-w.as_expr())==0

eta=4*s/3-2
fs=-s*s/4
ft=-t*t*(3*s-2*t)/(4*s)
p=(t*t/2+2*ft)/s
G= lambda y:ip(y,(s*s/2-s**4/4)/fs,(-2*ft+p*s**3-t**4/4)/ft)
H= lambda y:ip(y,z,p*fs/ft)
a,b=values(s,t,r*r/2+2*f,r**3/3+(eta+2)*f)
A=-2*f+a*s**3+b*t**3-r**4/4-f*G(r)
B=a*fs+b*ft-f*H(r)
assert cross(A,B,f)==-r*r*s*(r-s)*(r-t)**2/(4*(3*s-2*t))
assert az(A,r,-f*s*t*(5*s-4*t)/(3*(3*s-2*t)))
assert az(B,r,-f*t*(s-2*t)/(3*(3*s-2*t)))
print('Before q, third nonzero fails and the genuine earlier zero is sterile')

# q after exactly two: quotient trace needs no division by F(1).
a,b=values(s,t,v/2+2,eta+v/3+2)
A=-2+a*s**3+b*t**3-v/4-G(o)
B=a*fs+b*ft-H(o)
assert cross(A,B,v)==-s*(s-1)*(t-1)**2/(4*(3*s-2*t))
a,b=values(s,t,o/2,o/3)
A=a*s**3+b*t**3-o/4;B=a*fs+b*ft
assert A==-(6*s*t-4*s-4*t+3)/12 and B==-(3*s*t+s-2*t)/(12*s)
assert factor(resultant(A.numer.as_expr(),B.numer.as_expr(),tt)-3*(2*ss-1)*(3*ss-2))==0
print('After two real regulars, original q quotient cross and the honest-rank exception')

# q before all real nonzero regulars.
fsq=-s*s*(3-2*s)/4
Hg=lambda y:(y-1)/(3-2*s)
Gg=lambda y:-1+(s-1)*(y-1)/(3-2*s)
tap=(t**3/3-t*t/2-2*f/3)/(s*(s-1))
T0=t*t/2-s*tap
A=T0+s**3*tap-t**4/4-f*Gg(t)
B=-(f+T0/2)/2+fsq*tap-f*Hg(t)
assert cross(A,B,f)==t*t*(s-t)**2*(t-1)/(4*(2*s-3))
assert az(A,t,-f*s*(4*s-5)/(3*(2*s-3)))
assert az(B,t,-f*s*(2*s-1)/(3*(2*s-3)))
# q after exactly one nonzero.
q=4*(s-1)/(s*(3*s-2)); vv0=-4*s/(3*s-2)
hg=q*fs;gg=-2+q*s**3-vv0/4
H0=lambda y:(hg*(s-y))/(s-1)
G0=lambda y:(gg*(s-y)+(s*s-2)*(y-1))/(s-1)
p=(t**3/3-t*t/2+eta*f)/(s*(s-1))
u=t*t/2-p*s
A=u+p*s**3-t**4/4-f*G0(t)
B=(2*f+u)/vv0+p*fs-f*H0(t)
assert cross(A,B,f)==s*t*t*(s-t)*(t-1)**2/(4*(3*s-2))
assert az(A,t,-f*s*(5*s-4)/(3*(3*s-2)))
assert az(B,t,-f*(s-2)/(3*(3*s-2)))
print('q first or after one: both true nonzero cross tests, and original zero slopes')

s0=3*o/2
a=(t**3/3-t*t/2)/(s0*(s0-1))
b=t*t/2-a*s0
Hs=-s0*s0/8;Gs=s0*s0/2-s0**4/4
Ht=-b/4;Gt=b+a*s0**3-t**4/4
assert Gt-Gs*Ht/Hs==-t*t*(t-s0)**2/4
print('Cubic-honest original G/H contrast is genuinely independent')
