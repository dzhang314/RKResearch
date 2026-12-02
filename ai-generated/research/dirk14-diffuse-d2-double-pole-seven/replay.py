#!/usr/bin/env python3
from flint import fmpq_poly, fmpq
pint=fmpq_poly([-4238,-7741,12415,4200])
assert 4200%17 and all(int(pint(i))%17 for i in range(17))
lo,hi=fmpq(816,1000),fmpq(817,1000)
assert pint(lo)<0<pint(hi)
assert pint.derivative()(lo)>0 and pint.derivative().derivative()(lo)>0
mod=pint*(1/pint.leading_coefficient())
class K:
    def __init__(self,a=0):
        if isinstance(a,K):self.p=a.p
        elif isinstance(a,fmpq_poly):self.p=a%mod
        else:self.p=fmpq_poly([fmpq(str(a))])
    def __add__(x,y):return K(x.p+K(y).p)
    __radd__=__add__
    def __neg__(x):return K(-x.p)
    def __sub__(x,y):return x+-K(y)
    def __rsub__(x,y):return K(y)+-x
    def __mul__(x,y):return K(x.p*K(y).p)
    __rmul__=__mul__
    def __truediv__(x,y):
        d,a,_=K(y).p.xgcd(mod)
        assert d==fmpq_poly([1])
        return K(x.p*a)
    def __rtruediv__(x,y):return K(y)/x
    def __pow__(x,n):
        if n<0:return (1/x)**(-n)
        a=K(1)
        while n:
            if n%2:a=a*x
            x=x*x;n//=2
        return a
    def __eq__(x,y):return x.p==K(y).p
    def __bool__(x):return x!=0
X=K(fmpq_poly([0,1]))
O,I=K(),K(1)
def plus(a,b):
    return [(a[i]if i<len(a)else O)+(b[i]if i<len(b)else O)for i in range(max(len(a),len(b)))]
def mul(a,b):
    f=[O]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):f[i+j]=f[i+j]+x*y
    return f
def scale(a,c):return [x*c for x in a]
def hull(xs):
    f=[I]
    for x in xs:f=mul(f,[-x,I])
    return f
def ev(a,y):
    s=O
    for u in a[::-1]:s=s*y+u
    return s
def J(a):return [O,*[x/(i+1)for i,x in enumerate(a)]]
def dot(x,y):
    assert len(x)==len(y)
    return sum((a*b for a,b in zip(x,y)),O)
def fit(xs,ys):
    assert len(xs)==len(ys)
    a=[O]
    for i,(x,y) in enumerate(zip(xs,ys)):
        f=hull([u for j,u in enumerate(xs)if j!=i])
        a=plus(a,scale(f,y/ev(f,x)))
    return a
def div(x,y):
    r=I
    for v in y:r*=x-v
    return r
def find(x,xs):return next(i for i,y in enumerate(xs)if x==y)

# The actual upper real root, at zeta=-1 and first proper r=1/2.
zeta=-I
r=I/2;u=X;v=K(-2);z=K("3/2")
prior=[O,I,r,u,v,z]
address=sum((1/(zeta-y)for y in prior),O)
assert address!=0
y7=zeta+1/address
ys=[*prior,y7]
assert all(x!=y for j,x in enumerate(ys)for y in ys[:j])
assert all(x!=zeta for x in ys)
assert sum((1/(zeta-y)for y in ys),O)==0
Phi=hull(ys[1:])
F7=hull(ys)
D=lambda p:[i*a for i,a in enumerate(p)if i]
assert ev(D(F7),zeta)==0 and ev(D(D(F7)),zeta)!=0
Y=[O,I]
c=hull([O,zeta,zeta])
beta=2*zeta/5
bgn=1/(6*ev(c,I)*(1-beta))
Gn=scale([-beta,I],bgn)
gpol=mul(c,Gn)
gp=[ev(gpol,y)for y in ys]
cp=[ev(c,y)for y in ys]
assert gp[1]==I/6 and all(gp[1:]) and all(cp[1:])
def sca(s,tau):
    return [dot(fit(s,[K(int(i==j))for j in range(len(s))]),tau)
            for i in range(len(s))]
Ar= sca(ys[:3],[r,r*r/2,r**3/3+gp[2]])
h_r=dot(Ar,gp[:3])-gp[2]/2
assert h_r!=0
Hn=scale(mul([-I,I],Gn),h_r/((r-1)*gp[2]))
hs=[a*ev(Hn,y)for a,y in zip(cp,ys)]
assert all(hs[2:]) and hs[:2]==[O,O]
Dn=mul(fit([I,r],[K("3/2"),(dot(Ar,[y**3 for y in ys[:3]])-r**4/4)/gp[2]]),Gn)
a3=sca(ys[:4],[u,u*u/2,u**3/3+gp[3],u**4/4+cp[3]*ev(Dn,u)])
assert dot(a3,gp[:4])==hs[3]+gp[3]/2
assert len(Dn)==3
def divpoly(p,q):
    p=p[:]
    a=[O]*(max(len(p)-len(q)+1,1))
    for i in range(len(p)-len(q),-1,-1):
        a[i]=p[i+len(q)-1]/q[-1]
        for j,v in enumerate(q):p[i+j]=p[i+j]-a[i]*v
    return a,p
jg,rem=divpoly(J(gpol),c)
assert not any(rem) and len(jg)==3
P4=scale(plus(plus(plus(Hn,scale(Gn,I/2-gpol[2])),scale(jg,-1)),scale(Dn,-gpol[3])),1/gpol[4])
assert len(P4)==3
P={2:Gn,3:Dn,4:P4}
def tgt(j,y):
    return y**(j+1)/(j+1)+(ev(c,y)*ev(P[j],y)if j>=2 else O)
a4=sca(ys[:5],[tgt(j,v)for j in range(5)])
rows=[[O],[I/2,I/2],Ar,a3,a4]

kfun=lambda y:1/(zeta*(y-zeta)**2)-1/(zeta*zeta*(y-zeta))
kf=fit(ys[1:],[kfun(y)for y in ys[1:]])
assert kf[5]==0 and kf[4]==-1/(zeta*ev(Phi,zeta))
R=ev(J(mul(Y,gpol)),zeta)
assert R!=0 and bgn!=0
C4=-R*kf[4]/bgn
def partial(j,m):
    return [(dot(rows[i],[y**j for y in ys[:i+1]])-ys[i]**(j+1)/(j+1))/cp[i]
            for i in range(1,m)]
P[5]=plus(fit(ys[1:5],partial(5,5)),scale(hull(ys[1:5]),C4))
assert P[5][4]==C4
rows.append(sca(ys[:6],[tgt(j,z)for j in range(6)]))
P[6]=fit(ys[1:6],partial(6,6))
assert len(P[6])==5
rows.append(sca(ys,[tgt(j,y7)for j in range(7)]))
assert len(rows)==7

weights=[K(i)for i in (1,-2,3,-4,5,-6,7)]
eta=K("1/4")
raw=[[O]*7 for i in range(7)]
for i,A in enumerate(rows):
    for j,a in enumerate(A):raw[i][j]=eta*weights[i]*a/weights[j]
assert all(raw[i][j]==0 for i in range(7)for j in range(i+1,7))
act=lambda v:[dot(a,v)/eta for a in raw]
G=[a*b for a,b in zip(weights,gp)];H=[a*b for a,b in zip(weights,hs)]
assert act(G)==[h+g/2 for h,g in zip(H,G)]
for j in range(7):
    assert act([w*y**j for w,y in zip(weights,ys)])==[w*tgt(j,y)for w,y in zip(weights,ys)]
def action(p):
    v=act([w*a*ev(p,y)for w,a,y in zip(weights,cp,ys)])
    assert v[0]==0
    return fit(ys[1:],[x/(w*a)for x,w,a in zip(v[1:],weights[1:],cp[1:])])
for p in [Gn,mul(Y,Gn),Hn,Dn]:
    F=action(p)
    assert F[4]==F[5]==0
for j in range(4):
    F=action([O]*j+[I])
    assert F[5]==0
print("Seven literal distinct diffuse-D2 rows at a true double cofactor pole and simple hull critical point.")
print("All 49 original scalar outputs and the paid G,YG,H,D3 actual grade-nine actions pass.")
print("All four polynomial numerator directions of grade nine have original incoming outputs of degree at most four.")
print("Local signed test weights only; no scalar attachment, eighth row or ordinary order claim.")
