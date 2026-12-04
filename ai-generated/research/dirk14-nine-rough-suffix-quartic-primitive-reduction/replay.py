from core import *
assert mv<A('7.7e-441') and lip<A('1.83e-116')
assert A('1056.46')<J.det()<A('1056.47') and A('.8843790964710773133')<s<A('.8843790964710773134')
print('intrinsic real scale in (.8843790964710773133,.8843790964710773134); seven-variable contraction radius 1e-140, displacement <7.7e-441, Lipschitz <1.83e-116')
m0,m1=sd.m0.v,sd.m1.v
for t in [Z,s,m0,m1]+unused:assert 0 in T(t)
for i,t in enumerate(box[1:]):
 for u in box[1:][:i]+[Z,s]:assert abs(t-u)>A('.01')
alpha=[]
for t in (m0,m1):
 q=divmod(M4m,X-t)[0]*(O/nz(M4m.derivative()(t)));alpha.append((K*q).integral()(O))
assert A('14.55')<alpha[0]<A('14.56') and A('26.74')<alpha[1]<A('26.75')
Pstar=M4m*J2;bar=anchored(Pstar.integral());chk=divmod(gamma*J2,Km)[1]
assert all(0 in chk[i]for i in(2,3))
integral=(K*bar).integral()(O);dual=(Pstar*IK).integral()(O);summed=sum((gamma(z)*J2(z)/K.derivative()(z)for z in unused),Z)
for z in (integral-dual,dual-summed,integral-alpha[0]*bar(m0)-alpha[1]*bar(m1),bar(m0),bar(m1)):assert 0 in z and abs(z)<A('1e-110')
print('both anchored primitive conditions certified by the scalar equation and the integration identity; both nonzero cardinal coefficients checked')
for k,(v,w)in enumerate(((m0,m1),(m1,m0))):
 g,rr=results(v,w);d=rr[0][1]**2-4*rr[0][2]*rr[0][0];res=resultant(rr[0],rr[9])
 if k==0:
  assert A('-1470.53')<g<A('-1470.52') and A('-1.354e9')<d<A('-1.353e9') and A('8.590e11')<res<A('8.591e11')
  print('first measured clock .5448076...: one quadratic has discriminant in (-1.354,-1.353)e9; two-minor resultant in (8.590,8.591)e11')
 else:
  assert A('17147.9')<g<A('17148.0') and A('-7.352e19')<res<A('-7.351e19')
  print('first measured clock .0557440...: two-minor resultant in (-7.352,-7.351)e19; neither ordering permits the three required moments')
