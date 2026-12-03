#!/usr/bin/env python3
import sympy as S
Y,r,u=S.symbols("Y r u")
q=S.Rational
C=S.cancel;fac=S.factor
J=lambda p:S.integrate(S.expand(p),Y)
la=3*(r-1)*(r-2)
hr=r**3/(36*(r-1));hu=u**3*(2*r-u)/(36*(r-1)*(2*u-r))
F3=Y*(Y-r)*(Y-u);F4=(Y-1)*F3
pg=F3/(6*F3.subs(Y,1))
ph=S.interpolate([(0,0),(1,0),(r,hr),(u,hu)],Y)
p1=S.interpolate([(0,0),(1,0),(r,r*hr),(u,u*hu)],Y)
P=6*(r-1)*(3*Y*r*r-6*Y*r*u+3*Y*u*u+5*r**3+2*r*r*u-10*r*r-3*r*u*u+5*r*u-10*r+5*u)/(5*(2*r-u))
Q=(3*Y*r**3-12*Y*r*r*u-3*Y*r*r+3*Y*r*u*u+12*Y*r*u-3*Y*u*u+r**4+2*r**3*u-3*r**3+r*r*u*u+3*r*r*u-3*r*u*u)/(6*(r-1)*(r-2*u)*(2*r-u))
def sg(p):
 f=S.Poly(p,Y)
 return f.nth(2)+q(3,2)*f.nth(3)+q(9,5)*f.nth(4)+2*f.nth(5)
def TT(p):
 f=S.Poly(p,Y)
 return la*f.nth(3)+P*f.nth(4)
a0=sg(F4);b0=TT(F4).subs(Y,1); s0=sg(Y*F4)
rat=C(-a0/b0)
d=C(q(1,2)+rat-sg(pg)-rat*TT(pg).subs(Y,1))
check=fac(C(rat*(Q.subs(Y,1)-TT(ph).subs(Y,1)-d)-sg(ph)))

D=r*r*u+4*r*r+r*u*u-13*r*u+4*u*u
JH=r*r*u+r*r+r*u*u-4*r*u+u*u
assert C(check-(u-1)*JH**2/(2*(r-2*u)*D**2))==0
assert C(d-JH/(2*D))==0
assert C(S.resultant(a0,s0,u)+(5*r*r-5*r+1)/100)==0
assert C(S.resultant(a0,S.fraction(C(b0))[0],u)+27*(r-1)**2*(5*r-2)*(5*r*r-5*r+1)/50)==0
wtx=S.symbols("alpha")
pol=r*r-r+q(1,5)
def red(f):
 a,b=S.fraction(C(f.subs(u,1-r)))
 return C(S.rem(a,pol,r)*S.invert(S.rem(b,pol,r),pol,r))
du=q(1,2)+wtx-sg(pg)-wtx*TT(pg).subs(Y,1)
Rpol=red(wtx*(Q.subs(Y,1)-TT(ph).subs(Y,1)-du)-sg(ph))
assert red(sg(ph))==5*r/36-q(1,24)
assert S.gcd(S.fraction(red(sg(ph)))[0],pol)==1
assert red(S.discriminant(Rpol,wtx))==0
alpha=red(-S.Poly(Rpol,wtx).nth(1)/(2*S.Poly(Rpol,wtx).nth(2)))
ss=(1-r)/r
ar=-ss*(ss-2)*(5*ss*ss-14*ss+5)/(6*(ss-1)*(2*ss-1)*(ss*ss-4*ss+1))
assert red(alpha-ar)==red(du.subs(wtx,alpha))==0
print("Original delayed return: exact regular square and scalar polar with the same canceled height and zero self.")

rq,uq=q(13,12),q(13,20)
sub={r:rq,u:uq};de=-q(1,3);g0=q(1,6);g2=-q(1,6)
assert JH.subs(sub)==0
al=rat.subs(sub);assert al==-q(35,13)
hq=uq**3*(2*rq-uq)/(36*(rq-1)*(2*uq-rq));hrq=hr.subs(sub)
hdq=al*de;laq=la.subs(sub)
ys=[q(0),q(1),rq,uq,q(1)];gs=[q(0),g0,q(0),q(0),g2];hs=[q(0),q(0),hrq,hq,hdq]
def cp(nodes,v):
    return list(S.Matrix([[x**j for x in nodes]for j in range(1,len(nodes)+1)]).inv()*S.Matrix(v))
rr=[6*hrq,rq/2-6*hrq/rq]
uu=cp([q(1),rq,uq],[uq*uq/2,uq**3/3,uq**4/4+laq*hq])
dd=cp([q(1),rq,uq],[q(1,2),q(1,3)+g2,q(1,4)+3*g2/2+laq*hdq])
M=[[q(0)],[q(1,2),q(1,2)],[rq-sum(rr),*rr],[uq-sum(uu),*uu],[1-sum(dd),*dd,q(0)]]
def dot(a,b):return sum(x*y for x,y in zip(a,b))
C2=S.interpolate([(ys[i],(dot(M[i],[x**5 for x in ys])-ys[i]**6/6-2*gs[i])/hs[i])for i in (2,3,4)],Y)
R2=S.interpolate([(ys[i],dot(M[i],[h*x for x,h in zip(ys,hs)])/hs[i])for i in (2,3,4)],Y)
ws=list(map(q,[1,2,-3,4,2]))
P0=P.subs(sub);Q0=Q.subs(sub)
for i,y in enumerate(ys):
    h,g=hs[i],gs[i]
    tar=[y,y*y/2,y**3/3+g,y**4/4+3*g/2+laq*h,y**5/5+q(9,5)*g+h*P0.subs(Y,y),
         y**6/6+2*g+h*C2.subs(Y,y),g/2+h,h*Q0.subs(Y,y),h*R2.subs(Y,y)]
    ins=[[t**j for t in ys]for j in range(6)]+[gs,hs,[h*t for h,t in zip(hs,ys)]]
    raw=[ws[i]*a/ws[j]for j,a in enumerate(M[i])]
    assert all(dot(raw,[w*x for w,x in zip(ws,p)])==ws[i]*t for p,t in zip(ins,tar))
assert ws[1]+ws[4]==4 and ws[1]*gs[1]+ws[4]*gs[4]==0 and hdq==q(35,39) and M[4][-1]==0
print("Positive rational after-two return: all 45 original weighted comparisons, live nonzero pool.")
