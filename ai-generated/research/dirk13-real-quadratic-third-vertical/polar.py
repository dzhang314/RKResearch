from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'dirk13-real-seventeen-fixed-quadratic-support'))
from quad import *
t=t0;u=a;D0=t*t-6*t+1;W=t*t-4*t+1;Delta=5*t*t-22*t+5
x=-2*t*(t+1)/D0
C0=D0*(u-x)
aa=(t*(t+1)-u*(t-1)**2)/((u-t)*(6*t-2));gv=[o/2,o/2+aa*(t-1)];sites=[o,t]
Tlist,Qlist=dp(sites,gv,True)
def T(P):return sum((q*b for q,b in zip(Tlist,P.c)),O)
def U(P):return sum((q*b for q,b in zip(Qlist,P.c)),O)
def cat(values,xx,v):return inter(sites+[u],values+[v])
a1=[o,z];e2=aa+(t-1)/2;a2=[t-e2,e2];av=[-1/(t-1),1/(t-1)]
def power(y,k):return y**k
def oread(c,k,head):return sum((w*v**k*(g if head else o)for w,v,g in zip(c,sites,gv)),z)
diag=Qlist[0](u)-oread(av,0,True)
def vals(j,head):
 return [(oread(ar,j,head)-(z if head else s**(j+1)/(j+1)))/g for ar,s,g in zip([a1,a2],sites,gv)]
Tlist.append(cat(vals(3,False),z,oread(av,3,False))); Qlist.append(cat(vals(1,True),z,oread(av,1,True)+diag*u))
S=hull(sites);K=T(S);H=T(Y*S)-Y*K;C=Y*S.integ()-(Y*S).integ()
pp=inter(sites,[g*(s-u)for s,g in zip(sites,gv)]);L=Qlist[1]-u*Qlist[0]-T(pp)
R4=(S.integ()*H+C*K)*( (Y-u)*C-pp*H)-S*(C*L*H-pp.integ()*H**2)
assert not R4(x)
assert 6*(u-1)*(t-3)*H(z)==u*t*(t+1)
assert 3*(u-1)*K(z)==-u*(3*t-1)
assert 2*(t-3)*(3*t-1)*L(z)==-u*(t+1)*(t-1)**2
assert 2*(3*t-1)*pp(z)==-(u-1)*t*(t+1)
assert 6*(u-1)*(t-3)*D0**2*H(x)==-t*(t+1)*Delta*C0
assert 3*D0**4*C(x)==2*W*Delta*(t+1)**2*t**3

# physical regular fourth for the fifth determinant, only assuming necessary gamma and scalar/constant-head reads
g=-4*(u-1)*(t-3)*(t+1)*W*t**2/(C0*D0**2)
q2=K(x)*(x-u);q1=S.integ()(x)*(x-u)-K(x)*pp(x)-S(x)*L(x);q0=S(x)*pp.integ()(x)-S.integ()(x)*pp(x)
assert g*H(x)==C(x) and not (q2*g**2+q1*g+q0)
assert 3*(u-1)*D0**2*q2==(3*t-1)*C0**2
assert 3*D0**4*(2*q2*g+q1)==-2*(t+1)*Delta*C0*t**2*(t-1)**2
ediag=(S.integ()(x)+g*K(x))/S(x)
cards=[card(sites,j) for j in range(2)]
taps=[b.integ()(x)+g*T(b)(x)-ediag*b(x) for b in cards]
av4=g*Qlist[0](x)-ediag*g-oread(taps,0,True)
for j in range(4):
 assert oread(taps,j,False)+ediag*x**j==x**(j+1)/(j+1)+g*Tlist[j](x)
for j in range(2):
 assert oread(taps,j,True)+av4*u**j+ediag*g*x**j==g*Qlist[j](x)
for j in range(3):
 assert oread(av,j,False)==Tlist[j](u)
for j in range(2):
 assert oread(av,j,True)+diag*u**j==Qlist[j](u)
tilt=[o,t,u,x]
Tlist.append(inter(tilt,vals(4,False)+[oread(av,4,False),(oread(taps,4,False)+ediag*x**4-x**5/5)/g]))
Qlist.append(inter(tilt,vals(2,True)+[oread(av,2,True)+diag*u**2,(oread(taps,2,True)+av4*u**2+ediag*g*x**2)/g]))
S3=hull([o,t,x]);p2=inter([o,t,x],[gv[0]*(1-u),gv[1]*(t-u),g*(x-u)])
def red(M,Q):return Y*M.integ()-(Y*M).integ(),T(Y*M)-Y*T(M)+U(Y*Q)-Y*U(Q)
r1,b1=red(S3,O);r2,b2=red(-p2,Y-u)
V=r1*b2-r2*b1
assert not (V*(80*(t-3)*(3*t-1)*W)+D0**2*Y**2*hull([o,t,u,x])*(Y-x)**2).c
print('Q(t,u): true fourth scalar coordinates, including the Delta=0 double-slope payment, and independent degree-eight fifth determinant passed.')

# save numerator polynomials with generic param t,u,x, comparison against P4
