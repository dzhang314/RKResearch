"""Exact pure clean-twin highest prefix, unnormalized even at vanishing pooled p amplitude."""
import sympy as S
q=S.Rational
eq=lambda a,b=0:S.cancel(a-b)==0
u,k,Y=S.symbols("u k Y")
s=q(3,2)
beta=u*u*(u-s)/s**2
gs=q(4,3)*k*u*(1-u)-q(2,9)
ms=-q(9,64)
mu=-u*u*(9*u*u-30*u+27)/36
m=-q(1,6)+k*u*(u-1)*(u-s)
dS=S.Matrix([gs,0,beta])
dU=S.Matrix([k,0,0])
M=lambda j:S.Matrix([1,s**j,u**j])
L=M(2)/2-dS*s-dU*u
Z=dS*ms+dU*mu
C=M(5)/5-dS*s**4-dU*u**4
amp=S.Matrix([m,ms,mu])
assert all(eq(v)for v in M(3)/3-M(2)/2-dS*(s*s-s)-dU*(u*u-u))
assert all(eq(v)for v in M(4)/4+amp-dS*s**3-dU*u**3-L)
P=24*u**3-8*u*u-156*u+225
D=u*u*(2*u-3)*P
F0=-3*(u-1)*(2*u+5)
assert eq(S.Matrix.hstack(L,Z,C).det(),3*u*u*(2*u-3)*(D*k+F0)/5120)
assert S.gcd(D,F0)==1
k0=-F0/D
M0=-(24*u**4-26*u**3-165*u*u+297*u-45)/(6*u*P)
assert eq(m.subs(k,k0),M0)
W=L.cross(C).applyfunc(lambda z:S.factor(z.subs(k,k0)))
WZ=S.factor(W.dot(amp.subs(k,k0)))
imag=6*u*u-17*u+15
assert S.discriminant(imag,u)==-71
assert eq(WZ,-9*u*u*(u-1)*(u+3)*(2*u-3)**2*imag/(640*P))
wh=S.factor(sum(w*x*t for w,x,t in zip(W,amp.subs(k,k0),M(1))))
actualtau=-2*(12*u**3-94*u*u+147*u-45)/(3*u*imag)
assert eq(wh,WZ*actualtau)
print("three exact true high reads, affine k pivot coprime to its constant; unnormalized p=0 action retained")
v=-3
assert k0.subs(u,v)==q(4,729)
vv={u:v,k:q(4,729)}
L0,Z0,C0=[a.subs(vv)for a in (L,Z,C)]
assert L0.cross(C0)==S.zeros(3,1)
LZ=L0.cross(Z0)
assert LZ.dot(amp.subs(vv))==-q(405,32)
assert eq(sum(a*b*c for a,b,c in zip(LZ,amp.subs(vv),M(1).subs(vv))),
          actualtau.subs(u,-3)*LZ.dot(amp.subs(vv)))
assert actualtau.subs(u,-3)==-q(46,15)
print("u=-3 is an actual rank-two alternate pivot, not an extra horizon freedom")
assert k0.subs(u,2)==q(27,292) and M0.subs(u,2)==-q(65,876)
assert actualtau.subs(u,2)==q(31,15)
assert 0 not in [gs.subs({u:2,k:q(27,292)}),beta.subs(u,2), ms,mu.subs(u,2)]
print("rational regular prefix u=2 gives original live k=27/292, m=-65/876, tau=31/15")
