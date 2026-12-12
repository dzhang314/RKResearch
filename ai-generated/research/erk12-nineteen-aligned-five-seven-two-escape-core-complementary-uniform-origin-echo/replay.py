import sympy as sp
x,v,S=sp.symbols('x v S')
F=x*x*(2-x)
X=[1,2,2,S];V=[1,-4,0,S*S*(2-S)]
fp=lambda x,v:sp.Matrix([x,x*x,x**3,v,x**4+sp.Rational(1,5)*(x-1)*v])
gg=lambda x,v:sp.Matrix([(x*x-v)/2,(x**3-v)/3,(x**4+(x-2)*v)/4,(1-x)*v,(x**5+v*(x*x+x-3))/5])
M=sp.Matrix.hstack(*(fp(a,b)for a,b in zip(X,V)))
taps=M[:4,:].inv()*gg(x,v)[:4,:]
assert sp.cancel((M[4:,:]*taps-gg(x,v)[4:,:])[0]+(x-S)*(x-2)*(v-F)/5)==0
assert sp.cancel(taps[3].subs(v,F))==0
assert sp.cancel((sp.Matrix([[(a-1)*b for a,b in zip(X,V)]])*taps).subs(v,F)[0]-x*x*(x-1)*(3*x-7)/3)==0

drv=(sp.Matrix([[(a-1)*b for a,b in zip(X,V)]])*taps)[0]
assert sp.factor(M[:4,:].det())==-8*S*(S-2)*(S-1)
assert taps.subs({x:0,v:0})==sp.zeros(4,1)
assert taps.subs({x:2,v:0}).applyfunc(sp.cancel)==sp.Matrix([sp.Rational(4,3),sp.Rational(1,3),0,0])
assert sp.cancel(taps[3].subs({x:S,v:0})-S*(S-2)/(4*(S-1)))==0
assert sp.cancel(drv.subs({x:S,v:0})+S**3*(3*S*S-15*S+20)/12)==0
print("exact four-input first-seven harmonic and echo rows")

import sympy as sp
S,x,r,v=sp.symbols("S x r v");q=sp.Rational
X=[1,2,2,S,S]
V=[1,-4,0,S*S*(2-S),0]
W=[0,0,-q(4,3),S*S*(S-1)*(3*S-7)/3,-S**3*(3*S*S-15*S+20)/12]
B=lambda x,v:sp.Matrix([x,x*x,x**3,v,x**4+q(1,5)*(x-1)*v])
g=lambda x,v:sp.Matrix([q(1,2)*(x*x-v),q(1,3)*(x**3-v),q(1,4)*(x**4+(x-2)*v),(1-x)*v,q(1,5)*(x**5+v*(x*x+x-3))])
M=sp.Matrix.hstack(*(B(a,b)for a,b in zip(X,V)));Mi=M.inv()
U=sp.Matrix([[(a-1)*b for a,b in zip(X,V)]])*Mi
wb=lambda a,b:sp.factor((U*g(a,b))[0])
T=3*S*S-15*S+20
H=r*r*(2-r)-2*r*(r-1)*(r-S)/(2-S)
C0=[];E0=[]
for ff,fr,s0 in (([z**5 for z in X],r**5,x**6/6),([z*z*h for z,h in zip(X,V)],r*r*v,sp.S.Zero),(W,wb(r,v),sp.S.Zero)):
 A=sp.Matrix([ff])*Mi
 adv=lambda a,b:(A*g(a,b))[0]
 l2=sp.cancel((adv(2,0)-s0.subs(x,2))/W[2])
 ls=sp.cancel((adv(S,0)-s0.subs(x,S))/W[4])
 L=sp.cancel(((S-x)*l2+(x-2)*ls)/(S-2))
 E=sp.cancel(fr-(A*B(r,v))[0]-((r-1)*v-(U*B(r,v))[0])*L)
 C0.append(sp.factor(sp.cancel(adv(x,0)-s0-L*wb(x,0))))
 E0.append(E)

K=r*(r-1)*(r-2)*(r-S)
Fs=(4*S*(S-1)*T*(3*S*S-13*S+15),4*(S-1)**2,2*S*(S-1)*(S*S-6*S+10)*T)
for k,F in zip((0,2,S),Fs):
 assert all(sp.cancel(d.subs(x,k))==0 for d in C0)
 E=[sp.cancel(e.subs({x:k,v:H},simultaneous=True)/K).as_numer_denom()[0]for e in E0[:2]]
 assert all(sp.degree(f,r)==1 for f in E)
 res0=sp.factor(sp.resultant(*E,r))
 assert sp.cancel(res0/F)in (1,-1)
print("three true old clean ninth labels give only the padded row")
D=sp.Matrix([d.subs(x,r)for d in C0])
E=sp.Matrix([sp.cancel(e.subs({x:r,v:H},simultaneous=True))for e in E0])
Qe=(-9*S**3*r+18*S**3+3*S*S*r*r+29*S*S*r-66*S*S-4*S*r*r-28*S*r+60*S-8*r*r+20*r)
F0=r**3*(r-S)**3*(r-2)**2*(r-1)*Qe/((S-2)*T)
assert all(sp.cancel(z-f*F0)==0 for z,f in zip(D.cross(E),(-1,-q(1,6),q(1,6))))
assert sp.cancel(H-r*((S-4)*r*r+6*r-2*S)/(2-S))==0
assert H.subs({S:3,r:4})==-8
print("equal-clock clean ninth has the exact quadratic obstruction in its clock")
