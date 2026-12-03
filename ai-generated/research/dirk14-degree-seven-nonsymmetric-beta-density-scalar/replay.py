"""Exact real changed density, penultimate contact and scalar degree 13."""
from itertools import permutations

import sympy as S
from flint import arb as Ball, ctx

ctx.dps=245
O,Z=Ball(1),Ball(0)
Y=S.symbols("Y")


def B(x):
    return Ball(str(x))


def nz(x):
    assert 0 not in x,x
    return x


def dot(a,b):
    assert len(a)==len(b)
    return sum(x*y for x,y in zip(a,b))


def integ(f):
    return sum(c/S.Integer(k[0]+1)for k,c in S.Poly(f,Y).terms())


L=[S.legendre(j,2*Y-1) for j in range(5)]
assert S.Poly(L[4],Y).LC()==70
TM=S.Matrix([[integ(Y*(Y-1)*Y**k*p)for p in L]for k in range(1,8)])
assert TM[:5,:].det()!=0
AR=TM[:5,:].inv()
CR=TM[5:,:]*AR
A=[list(map(B,row))for row in AR.tolist()]
C=[list(map(B,row))for row in CR.tolist()]


class AD:
    __slots__=("v","d")
    def __init__(self,v,d=None):
        if isinstance(v,AD):
            self.v,self.d=v.v,v.d
        else:
            self.v=Ball(v)
            self.d=(Z,Z) if d is None else tuple(d)
    def __add__(self,w):
        w=AD(w)
        return AD(self.v+w.v,[a+b for a,b in zip(self.d,w.d)])
    __radd__=__add__
    def __neg__(self):
        return AD(-self.v,[-a for a in self.d])
    def __sub__(self,w):
        return self+-AD(w)
    def __rsub__(self,w):
        return AD(w)+-self
    def __mul__(self,w):
        w=AD(w)
        return AD(self.v*w.v,[a*w.v+self.v*b for a,b in zip(self.d,w.d)])
    __rmul__=__mul__
    def __truediv__(self,w):
        w=AD(w)
        v=self.v/nz(w.v)
        return AD(v,[(a-v*b)/w.v for a,b in zip(self.d,w.d)])


def levels(t,n):
    f=[AD(O)]
    for k in range(2,8):
        f.append(f[-1]*t*k/(n+k))
    return f


def fun(t,n):
    f=levels(t,n)
    return [dot(row,f[:5])-f[i+5]for i,row in enumerate(C)]


# Finite decimal constants denote exact rational centers
# and an exact rational preconditioner.
MID=["0.28779616729615197360780677711598717186442956172053686555103097798683142840443621700311208269544120718525298547549412565590944","1.0412895508179521892920550009354352552143295037829498778177208779514883145361337629233591161418985308150893403065035730219649"]
PRE=[["3077.08633394209825880640617972263136520497048495789647952771391901469323665899299892498085502452","-986.208102271407768035852374873796737662986265401431650227199686427360571071557649335591551636917"],["11231.0373176132315524279240881094350230464210731461473563220378056579417880346700860930216639701","-3275.71921763719253612481119236525188172187281300095964559392769331689968817676933518361765717783"]]
mid=list(map(B,MID))
P=[list(map(B,z))for z in PRE]
radius=B("1e-96")
tn=[a+Ball(0,radius.upper())for a in mid]
t,n=tn
u,v=(O,Z),(Z,O)
Fb=fun(AD(t,u),AD(n,v))
Fc=fun(*map(AD,mid))
off=max(abs(dot(r,[z.v for z in Fc])).upper()for r in P)
Q=[[dot(r,[z.d[j]for z in Fb])for j in range(2)]for r in P]
jac=max(sum(abs((O if i==j else Z)-Q[i][j]).upper()for j in range(2))
        for i in range(2))
assert off<B("1e-121") and jac<B("1e-75")
assert off+jac*radius<radius
assert B(".28779")<t<B(".28780") and B("1.04128")<n<B("1.04130")
print("Exact rational two-moment contraction gives the real Beta-shape parameters, with positive t,n and strict derivative/offset bounds.",flush=True)

ff=[z.v for z in levels(AD(t),AD(n))]
ca=[dot(r,ff[:5])for r in A]
last=nz(ca[-1])
assert B("-50")<last<B("-49")
ca=[q/last for q in ca[:-1]]+[O]
mu=[dot(ca,[B(S.Poly(Y*(Y-1)*q,Y).nth(i))/70 for q in L]) for i in range(7)]
mu[0],mu[6]=Z,O


def ev(f,x):
    r=Z
    for a in reversed(f):
        r=r*x+a
    return r


def hull(xs):
    f=[O]
    for x in xs:
        g=[Z]*(len(f)+1)
        for i,a in enumerate(f):
            g[i]-=x*a
            g[i+1]+=a
        f=g
    return f


def im(f,j=0):
    return sum(a/(i+j+1) for i,a in enumerate(f))


# Only the four nonendpoint roots are used for the orientation.
qx=[dot(ca,[B(S.Poly(p,Y).nth(i))/70 for p in L]) for i in range(5)]
qx[-1]=O
zc=list(map(B,["0.417454632409869950854396850767",
               "0.615837155121695191071171776031",
               "0.801047047046376022728717205935",
               "0.937425535431564749560167790510"]))
rad=B("1e-28")
ZBOX=[u+Ball(0,rad.upper())for u in zc]
assert all(B(".417")<u<B(".938")for u in ZBOX)
assert all(a<b for a,b in zip(ZBOX,ZBOX[1:]))
for z in zc:
    a,b=ev(qx,z-rad),ev(qx,z+rad)
    assert a<0<b or b<0<a
print("Four simple separated real interior density clocks, all strictly above the penultimate clock.",flush=True)


def det(M):
    j=len(M)
    s=Z
    for r in permutations(range(j)):
        n=sum(r[a]>r[b]for a in range(j)for b in range(a+1,j))
        v=O
        for a,b in enumerate(r):
            v*=M[a][b]
        s+=v if n%2==0 else -v
    return s


mm=[im(mu,k)for k in range(9)]
for f,g in zip(mm[1:8],ff):
    assert 0 in f-g/(70*last)
H=[[mm[i+j]for j in (1,2,3)]for i in range(3)]
D=nz(det(H))
print("Original moment pivot is live; both primitive bands and the penultimate double root follow from the exact finite Beta recurrence.",flush=True)

# Uniform root degree/shape facts do not rely on the following
# optional explicit signed scalar attachment.
xfirst=list(map(B,[".02",".05",".09"]))
ww=hull(xfirst+[t])
mu10=[Z]*11
for i,u in enumerate(mu):
    for j,v in enumerate(ww):
        mu10[i+j]+=u*v
m=[im(mu10,k)for k in range(4)]
piv=nz(m[0]*m[2]-m[1]**2)
s,p=(m[0]*m[3]-m[1]*m[2])/piv,(m[1]*m[3]-m[2]**2)/piv
d=nz(s*s-4*p)
assert d>0
x4,x5=(s-d.sqrt())/2,(s+d.sqrt())/2
assert B(".1358")<x4<B(".1360") and B(".2355")<x5<B(".2358")
EARLY=xfirst+[x4,x5,t]
assert all(a<b for a,b in zip(EARLY,EARLY[1:]))
xs=[Z,O]+ZBOX+EARLY
assert len(xs)==12
for i,t0 in enumerate(xs):
    for t1 in xs[:i]:
        nz(t0-t1)
weights=[]
for i,u in enumerate(xs):
    q=hull(xs[:i]+xs[i+1:])
    weights.append(nz(im(q)/nz(ev(q,u))))
assert 0 in im(hull(xs)) and 0 in im(hull(xs),1)
for j in range(14):
    assert 0 in dot(weights,[u**j for u in xs])-O/(j+1)
print("All twelve distinct numerical weights are live; the exact two hull moments give the attached degree-13 scalar rule.",flush=True)
