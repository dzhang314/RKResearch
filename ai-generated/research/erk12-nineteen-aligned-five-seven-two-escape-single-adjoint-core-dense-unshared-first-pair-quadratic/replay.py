#!/usr/bin/env python3
import sympy as S

def same(a,b,label):
    if S.cancel(a-b)!=0:
        raise SystemExit("FAIL: "+label)
x,z,y,W,V=S.symbols("x z y W V")
q=lambda a:3*a*a-15*a+20
f=lambda a:a*a*(2-a)
k=lambda a:a*a*(a-1)*(3*a-7)/3
T=lambda a:a**3*q(a)
r3=lambda a:-a*((z-4)*a*a+6*a-2*z)/(z-2)
for a,b in [(0,0),(1,1),(2,-4),(z,f(z))]:
    same(r3(a),b,"actual cubic calibration")
same(S.discriminant((z-4)*x*x+6*x-2*z,x),8*(z-2)**2+4,"nonzero roots simple")
same(z*r3(z)+2*T(z)/16*r3(2),-z**3*(3*z*z-13*z+16)/2,"initial pair raw moment")
assert S.discriminant(3*z*z-13*z+16,z)==-23

# The exact reverse primitive calibration, with no division by the
# raw breaking site's effective ordinary weight.
O=S.symbols("O")
U2=O/3+V/12
U1=2*O-V/2-2*U2
same(U1+16*U2,32*O/5+3*V/5+ (V+4*O)/15,"reverse doubled degree-four advance")
same(-4*U2,-(V+4*O)/3,"raw break fifth read before any division")
Fz=f(z)
S2=((z**3-Fz)/3-(z*z-Fz)/2)/2
S1=(z*z-Fz)/2-2*S2
same((1-z)*Fz-S1,k(z),"fresh harmonic fifth feature")
same(S1+16*S2,z**5/5+(z*z+z-3)*Fz/5-k(z)/5,"fresh degree-four advance")
same(k(z)+f(z)*(3*z*z+3*z-14)/12,-T(z)/12,"raw echo subtraction")
print("exact reverse harmonic and raw-echo primitive constants; first-pair raw moment has negative discriminant")

# Forward early paired clock: standard Vandermonde recovery of
# pooled ordinary scalar taps followed by the three v-mark taps.
def rat(a): return S.factor(S.cancel(a))
def card(nodes,mom):
    vs=[]
    for a in nodes:
        P=S.Poly(S.prod(x-b for b in nodes if b!=a),x)
        vs.append(rat(sum(P.nth(i)*v for i,v in enumerate(mom))/S.prod(a-b for b in nodes if b!=a)))
    return vs
def taps(nodes,clock,w):
    mom=[clock**2/2,clock**3/3,clock**4/4,(clock**5-w)/5][:len(nodes)]
    return [rat(v/a) for v,a in zip(card(nodes,mom),nodes)]
W7=-T(z)/12
u7=taps([1,2,z],z,W7)
sz=rat(u7[2]*f(z));s2=rat(W7-(z-1)*sz);s1=-s2-sz
Kz=rat((s1+4*s2+z*z*sz)/W7)
K=rat(3+(Kz-3)*(y-2)/(z-2))
Lz=rat((sum(a**5*b for a,b in zip([1,2,z],u7))-z**6/6)/W7)
same(Lz,-Kz/3,"fifth clean calibration is -K/3")
U=taps([1,2,z,y],y,W)
raw=r3(y)
s1=card([1,2,z],[-U[3]*raw,W-y*U[3]*raw,K*W-y*y*U[3]*raw])[0]
F1=rat(s1-U[0])
F2=rat(sum(a**5*b for a,b in zip([1,2,z,y],U))-y**6/6+K*W/3)
A=(3*z*z-4*z-8)*y*y+(-9*z**3+29*z*z-28*z+20)*y+18*z**3-66*z*z+60*z
rem=rat(F1.diff(W)*F2.subs(W,0)-F2.diff(W)*F1.subs(W,0))
same(rem,y*y*(y-2)*(y-z)**2*A/(30*(z-2)*(z-1)*q(z)),"actual paired quadratic")
print("exact pooled-tap elimination gives the true normalized first-pair quadratic")
