"""Symbolic compatibility and residual over the symmetric quadrature function field."""
from fqvec import *
from functools import reduce
import json
O,Z=K(1),K(0)
def scale(p,u):return [u*t for t in p]
def mul(a,b):
 out=[Z]*(len(a)+len(b)-1)
 for i,x in enumerate(a):
  for j,y in enumerate(b):out[i+j]=out[i+j]+x*y
 return out
def ev(p,x):
 a=Z
 for t in reversed(p): a=t+x*a
 return a
def I(p):return [Z]+[x/(i+1)for i,x in enumerate(p)]
def ell(p):return sum((x/(i+1) for i,x in enumerate(p)),Z)
def prod(L):return reduce(lambda a,b:a*b,L,O)
def nd(L):return reduce(mul,([-y,O]for y in L),[O])
def wsCard(L):
 w=[]
 for y in L:
  p=nd(z for z in L if z!=y)
  q=sum((a/(2*j+1)for j,a in enumerate(p)),Z)
  w.append(q/(2*ev(p,y)))
 return w
zc=[-U,T,S,-S,-T,U]
xs=[(z+O)/2 for z in zc]; ys=[O-x for x in xs]
q=[U*U,T*T,S*S,O]
W=wsCard(q)
w=[W[j]for j in [0,1,2,2,1,0]]
xn=[Z,-O,O]; yc=xn; v0=[-O,2*O]
H0=mul(xn,v0); H1=mul(H0,mul(v0,v0))
VH=[I(H0),I(H1)]
V1=mul(xn,xn); r=ys[0]; V2=nd([Z,O,K(FQ(1,2)),r])
fiv=[w[i]*ev(H0,xs[i])*prod(zc[i]-z for j,z in enumerate(zc)if i!=j)for i in range(6)]
invfiv=[1/g for g in fiv]
card=[nd(ys[j]for j in range(4)if j!=i)for i in range(4)]
evcard=[ev(p,ys[i])for i,p in enumerate(card)]
hs=[H0,H1]
Cs=[];dCs=[];EE=[];dEE=[];Js=[]
for h,VH0 in zip(hs,VH):
 qh=lambda p:ell(mul(VH0,p))
 fs=[ell(mul(VH0,mul(yc,p))) for p in card]
 cps=[v/a/ev(yc,y)for v,a,y in zip(fs,evcard,ys[:4])]+[Z,Z]
 weights=w[5]*ev(h,xs[5])
 dcp=[-weights*ev(yc,ys[4])*ev(p,ys[4])/ev(yc,y)/a for p,a,y in zip(card,evcard,ys[:4])]+[weights,Z]
 Cs.append(cps);dCs.append(dcp)
 dt=lambda a,b:sum((u*v for u,v in zip(a,b)),Z)
 EE.append(dt(cps,ys)-qh([Z,O]));dEE.append(dt(dcp,ys))
 Js.append([wi*(ev(VH0,K(FQ(1,2)))*ev([Z,4*O,-4*O],x)-ev(VH0,x))for x,wi in zip(xs,w)])
def delt(wV):
 d0=-ev(I(wV),ys[0])*fiv[0];d1=-ev(I(wV),ys[1])*fiv[1];c1=ev(wV,ys[0])*fiv[1]
 b0=(d1-d0)/(zc[1]-zc[0]);b1=c1/(zc[1]-zc[0])
 return [g*(d0+b0*(z-zc[0]))for g,z in zip(invfiv,zc)],[g*b1*(z-zc[0])for g,z in zip(invfiv,zc)]
def row(k,poly):
 dl,tl=delt(poly); V=ell(poly)
 cz=[a+b for a,b in zip(Cs[k],Js[k])];tc=dCs[k]
 return [EE[k]*V+dt(cz,dl),dEE[k]*V+dt(tc,dl),dt(cz,tl),dt(tc,tl)]
rows=[row(i,v)for i,v in [(0,V1),(0,V2),(1,V1),(1,V2)]]
a,b,c,d=rows
assert not b[2] and not b[3] and not d[2] and not d[3]
assert not (d[1]-U*U*b[1])
h=d[0]-U*U*b[0]
# Coupled first-column equations, after clearing the nonzero divisor in g=-b0/b1.
L=a[0]*b[1]-a[1]*b[0];K1=a[2]*b[1]-a[3]*b[0]
M=c[0]*b[1]-c[1]*b[0];K2=c[2]*b[1]-c[3]*b[0]
R=M*K1-L*K2
D=R/h
assert R==D*h
print('exact function-field identity: fourth gate eliminant is a multiple of the mesh equation',flush=True)
def store(q):return dict(num=[[str(c)for c in p.coeffs()]for p in q.n],den=[str(c)for c in q.d.coeffs()])
def write():
 with open('exact-function8.json','w')as f:json.dump(dict(H=store(h),remaining=store(R),quotient=store(D),b=[store(q)for q in b],L=store(L),K1=store(K1),M=store(M),K2=store(K2)),f,separators=(',',':'))
if __name__=='__main__':write()
if __name__=='__main__':print('quotient denominator factors:',D.d.factor(),flush=True)
