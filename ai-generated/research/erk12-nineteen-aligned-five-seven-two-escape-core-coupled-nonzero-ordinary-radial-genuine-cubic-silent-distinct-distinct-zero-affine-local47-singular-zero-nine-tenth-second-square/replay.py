from pathlib import Path
from hashlib import sha256

base=Path(__file__).resolve().parent.parent
pins=[["erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-zero-nine-tenth-first-jet","14aaef1d8c3c46d3116527fa26c062a1b628f998c253e0e7aef83b28ad914a23"],["erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-zero-nine-tenth-ingress","d19b852ade9fdef556f913bd4c872d69e4618efc743aeb6b2210b94f963eaff0"],["erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-zero-nine-slope","c5419ad42646d8594bd4b51c3a41a40a6413bbe5edde58c2ab860d9197efed90"]]
for name,d in pins:
    assert sha256((base/name/'SHA256SUMS').read_bytes()).hexdigest()==d

p=47
class J:
    def __init__(self,*a):
        self.a=tuple(int(x)%p for x in (tuple(a)+(0,0,0,0))[:4])
    def __getitem__(self,i):
        return self.a[i]
    def __eq__(self,b):
        return self.a==lift(b).a
    def __add__(self,b):
        b=lift(b)
        return J(*(x+y for x,y in zip(self.a,b.a)))
    __radd__=__add__
    def __neg__(self):
        return J(*(-x for x in self.a))
    def __sub__(self,b):
        return self+-lift(b)
    def __rsub__(self,b):
        return lift(b)+-self
    def __mul__(self,b):
        b=lift(b)
        return J(*(sum(self[j]*b[i-j]for j in range(i+1))for i in range(4)))
    __rmul__=__mul__
    def __truediv__(self,b):
        b=lift(b)
        inv=pow(b[0],-1,p)
        c=[]
        for i in range(4):
            c.append((self[i]-sum(c[j]*b[i-j]for j in range(i)))*inv%p)
        return J(*c)
    def __rtruediv__(self,b):
        return lift(b)/self
    def __pow__(self,n):
        assert n>=0
        c=J(1)
        for _ in range(n):
            c=c*self
        return c
    def drop(self,n):
        assert not any(self.a[:n])
        return J(*self.a[n:])
def lift(a):
    return a if isinstance(a,J)else J(a)

def ev(c,x):
    z=J()
    for a in reversed(c):z=z*x+a
    return z

t=J(0,1)
# Residues of the exact paid coefficient tuple (-2/5,16/33,d2).
r=J(9,19,15)
d5=lambda u:132*u**5-330*u**4+300*u**3-120*u*u+20*u-1
A,B=d5(2*t),d5(t)
h1=3-40*t
h2=-2*(4752*t**5-5280*t**4+1800*t**3-240*t*t+1)
h3=-528*t**5
f=lambda x:x*x*(2-x)
k=(2+h1*r+h2*r*r+h3*r**3)/(3*A*f(r))
K2=h3+3*A*k
a=4*K2/A
e=-(h2-6*A*k+r*K2)/K2
j=-2/(r*K2)
xi=(e-2)/j
gam=20-8*e+3*j
q2=4-2*e+j
q2t=q2.drop(1)
assert q2t[0]==36
d=-3+12*k
D2=-6+(16*B-5*A)/A+12*k
# Source old-clock proof cancels the common t identically as a rational
# function of t,r. Thus the arbitrary third coefficient of r does not
# affect the second coefficient of this evaluated quotient.
zet=-(D2/a+gam*(xi*r-1)/4).drop(1)/(r*(1-2*xi)).drop(1)
beta=gam/4-2*zet
pi=a*r*beta/(d-a*zet)
chi=1-3*j/(2*pi)
E=2*zet-2*chi/3-3*e+3*j/2+J(14)/3
Q=lambda x:x*x-e*x+j
T=lambda x:x*x-(2+xi*pi)*x+pi
D=lambda x:D2+d*(x-2)
P=lambda x:-4*d5(t*x)/(3*A)
m=lambda x:J(1)/3+(A+4*B)*(x-2)/(3*A)+k*(x-1)*(x-2)
L_c=lambda x:(4*zet*(x-2)+gam+2-e-4*chi*(x-1))/5
B_E=lambda x:3*j*(4*x*x+a*(x-r)*(4*E*(x-1)/5-q2*(x-2)))+a*L_c(x)*((4*r*beta-2*j)*x+2*j*r)
assert B_E(J(2)).a[:2]==(0,0)
be2=B_E(J(2))[2]
beprime=(-576*pow(5,-1,47))%47
eta=-be2*pow(beprime,-1,47)%47
X=J(2,0,eta)
assert B_E(X).a[:3]==(0,0,0)
print('original second compatibility at 2, unit derivative, actual (X10-2)/t²',be2,beprime,eta,flush=True)

Jm=lambda x:(x-1)*Q(x)*a*(x-r)
Dg=lambda x:3*j*T(x)+pi*D(x)*L_c(x)
Hg=lambda x:f(x)*Dg(x)+pi*L_c(x)*Jm(x)
Dt,Ht=Dg(X).drop(1),Hg(X).drop(1)
assert (Dt[0],Ht[0])==(14,38)
V=Ht/Dt
W=P(X)-m(X)*V
assert (V[0],W[0],W[1])==(43,0,-V[1]*pow(3,-1,47)%47)
print('original divided tenth head pivots and actual (V10+4)/t,W10/t',Dt[0],Ht[0],V[1],W[1],flush=True)

# Construct the true polynomial N by exact monic division in X first.
dc=(-1,20,-120,300,-330,132)
Nc=[-16*b*t**i/A for i,b in enumerate(dc)]
Nc[3]+=20;Nc[4]-=15;Nc[5]+=3
nd=[J()for _ in range(5)]
for u in range(4,-1,-1):
    nd[u]=Nc[u+1]
    Nc[u]+=2*nd[u]
assert Nc[0]==0
N=lambda x:ev(nd,x)
T2=pi*q2/j
Td=2-xi*pi
y1=-T2[1]*pow(Td[0],-1,47)%47
y2=-(T2[2]+Td[1]*y1+y1*y1)*pow(Td[0],-1,47)%47
y=J(2,y1,y2);z=2+xi*pi-y
assert T(y).a[:3]==T(z).a[:3]==(0,0,0) and (y[1],z[0])==(35,29)
Vy=N(y).drop(1)/D(y).drop(1)
Wy=P(y)-m(y)*Vy
Vz=N(z)/D(z)
Wz=P(z)-m(z)*Vz
assert (Vy[0],Wy[0])==(44,31)
ed=(4-e).drop(1)/q2t
assert ed[0]==(-27*pow(11,-1,47))%47
tR0=lambda x:t*f(x)-4*(x-1)*Q(x)/q2t
tR1=lambda x:(x-1)*(x-2)*(-3*t/2-1/q2t+(x+2-e)*(J(5)/2+ed)/q2t)
tR2=lambda x:(x-1)*(x-2)*(t+(x+2-e)/(3*q2t))
def near_row(u,v,w):
    r0,r1,r2=[fn(u).drop(1)for fn in (tR0,tR1,tR2)]
    return ((v*r1-3*u*w/2).drop(1)[0],(v*r2+(u-2)*w).drop(1)[0],(v*v-v*r0)[0])
n1,n2,nb=near_row(y,Vy,Wy)
f1=(Vz*tR1(z)-3*z*t*Wz/2)[0]
f2=(Vz*tR2(z)+t*(z-2)*Wz)[0]
fb=(t*t*Vz*Vz-t*Vz*tR0(z))[0]
u1,u2,ub=near_row(X,V,W)
assert nb==44 and fb==0 and ub==0
det=(n1*f2-n2*f1)%47
print('true near old offset second coefficient and scaled square rows near,far,tenth',y2,(n1,n2,nb),(f1,f2,fb),(u1,u2,ub),flush=True)
print('old scaled square determinant',det,flush=True)
if det==0:
    print('retain rank-drop/linear compatibility; do not divide the old determinant',flush=True)
else:
    K=(nb*f2-n2*fb)*pow(det,-1,47)%47
    U=(n1*fb-nb*f1)*pow(det,-1,47)%47
    residual=(u1*K+u2*U-ub)%47
    print('actual K=tk,U=tu and leading original tenth square residual',K,U,residual,flush=True)
