"""Current original affine third-receiver cross, with the after-first degeneration."""
from sympy import cancel, factor, symbols
s,t,g,w=symbols('s t g w')
B=(1/g-1)/(t-s);A=1-B*s
G=lambda x:(s+t)*x**3/3-s*t*x*x/2-x**4/4
H=lambda x:A*x*x/2+B*x**3/3
I=lambda f:f(s)*w*(w-t)/(s*(s-t))+g*f(t)*w*(w-s)/(t*(t-s))
D=(g*t-s)**2+2*g*(s-t)**2
N=(g*t-s)*(g*t*t-s*s)
p=factor(G(w)*I(H)-H(w)*I(G))
assert factor(p-w**3*(s-w)*(t-w)*(N-D*w)/(24*g*(s-t)**2))==0
old=s*s/(t*(3*s-2*t))
assert factor((N-D*t).subs(g,old))==0
print('Exact original two fourth probes: affine factor N−Dw, and old forced ratio reduces w to t')
