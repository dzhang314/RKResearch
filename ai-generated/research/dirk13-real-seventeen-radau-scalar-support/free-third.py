from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'dirk13-real-seventeen-fixed-quadratic-support'))
from quad import *
t=t0;u=a;x=d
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
rc=R4(x)
theta=x*(t**2-6*t+1)+2*t*(t+1)
assert 48*(u-1)*(3*t-1)*(t-3)**2*rc==x**2*(x-1)**2*(u-x)**2*(t-x)**2*theta**2
print('Q(t,u,x): first arbitrary vertical after two fixed scalar clocks gives the exact u-independent fourth-scalar square.')
