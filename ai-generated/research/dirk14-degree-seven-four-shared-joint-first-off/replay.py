#!/usr/bin/env python3
"""Deflated exact real four-shared and first-off original-row fixture."""
import contextlib,io
from pathlib import Path
from runpy import run_path
from math import prod
import sympy as S
path=Path(__file__).resolve().parent.parent/"dirk14-degree-seven-nonzero-sixth-scaled-real-clean-bank"/"replay.py"
from hashlib import sha256
assert sha256((path.parent/"SHA256SUMS").read_bytes()).hexdigest()==(
    "86c02ea0753c65ca29c516ce1499a4f866065ff91263fab6fd1728837184629c")
assert sha256(path.read_bytes()).hexdigest()==(
    "fc77bccf85017025bf43f557b3f591486273f5454e8e56e1d8b9ef2cbd801152")
with contextlib.redirect_stdout(io.StringIO()):
    pre=run_path(str(path))
de=run_path(str(Path(__file__).with_name("deflation.py")))
Q=S.Rational
A=S.Symbol("A")
i_shared=(0,3,5);i_old=(3,5,0);i_anchor=1;i_first_off=6
def plist(f,varlist):return list(S.Poly(f,*varlist).terms())
depth=[]
for j in (7,6,5):
    P=S.Poly(S.jacobi(j,1,1,2*A-1),A).monic()
    depth.append([P.nth(k)for k in range(8)])
def rat(f,vars):
    p,q=S.fraction(S.cancel(f))
    return [plist(p,vars),plist(q,vars)]
eps0=[rat(e,(pre["u"],pre["t"]))for e in pre["eps"]]
T0=[rat(e,(pre["t"],))for e in pre["F"]]
def primitives(B):
    O,Z=B(1),B(0)
    def evalp(p,x):return sum((a*x**j for j,a in enumerate(p)),start=Z)
    def integr(p,x=O):return sum((a*x**(j+1)/(j+1)for j,a in enumerate(p)),start=Z)
    def hp(xs):
        p=[O]
        for x in xs:
           q=[Z]*(len(p)+1)
           for i,a in enumerate(p):
                q[i]=q[i]-x*a
                q[i+1]=q[i+1]+a
           p=q
        return p
    def cards(X):
        H=[hp(X[:i]+X[i+1:])for i in range(len(X))]
        return [[a/evalp(p,x)for a in p]for p,x in zip(H,X)]
    def ip(X,y):
        C=cards(X)
        return [sum((a*w[k]for a,w in zip(y,C)),start=Z)for k in range(len(y))]
    def row(X,x,k={}):
        return [integr(p,x)+sum((a*p[j]for j,a in k.items()),start=Z)for p in cards(X)]
    def dot(x,y):return sum((a*b for a,b in zip(x,y)),start=Z)
    def rf(A,xs):
        def af(p):
            return sum((B(a)*prod(v**j for v,j in zip(xs,e))for e,a in p),start=Z)
        return af(A[0])/af(A[1])
    return evalp,integr,hp,cards,ip,row,dot,rf
hd,td,ud,vd=S.symbols("h t u v")
Dpoly=plist(S.sympify("216*h**3*u**2*v**2 - 216*h**3*u**2 - 864*h**3*u*v**2 + 1080*h**3*u*v - 216*h**3*u + 216*h**3*v**2 - 216*h**3*v + 72*h**2*t**3*u**2*v**2 + 108*h**2*t**3*u**2*v + 36*h**2*t**3*u**2 - 288*h**2*t**3*u*v**2 - 144*h**2*t**3*u*v + 72*h**2*t**3*u + 72*h**2*t**3*v**2 + 72*h**2*t**3*v - 216*h**2*t**2*u**2*v**2 - 216*h**2*t**2*u**2*v + 72*h**2*t**2*u**2 + 1008*h**2*t**2*u*v**2 - 432*h**2*t**2*u*v + 36*h**2*t**2*u - 288*h**2*t**2*v**2 + 36*h**2*t**2*v + 36*h**2*t*u**2*v**2 + 108*h**2*t*u**2*v - 288*h**2*t*u*v**2 + 36*h**2*t*u*v + 108*h**2*t*v**2 - 6*h*t**6*u*v - 6*h*t**6*u - 18*h*t**6*v**2 - 6*h*t**6*v - 18*h*t**5*u**2*v - 12*h*t**5*u**2 + 48*h*t**5*u*v**2 + 72*h*t**5*u*v - 12*h*t**5*u + 48*h*t**5*v**2 - 12*h*t**5*v - 6*h*t**4*u**2*v**2 + 36*h*t**4*u**2*v - 6*h*t**4*u**2 - 168*h*t**4*u*v**2 + 24*h*t**4*u*v - 12*h*t**4*v**2 + 36*h*t**3*u**2*v**2 - 18*h*t**3*u**2*v + 48*h*t**3*u*v**2 - 12*h*t**2*u**2*v**2 + t**8*u + t**8*v + t**7*u**2 - 5*t**7*u*v - t**7*v**2 + 4*t**6*u*v**2 - t**5*u**2*v**2"),(hd,td,ud,vd))
def system(vals,B,read=False,deflated=True):
    O,Z=B(1),B(0)
    ev,J,hull,card,ip,row,dot,rf=primitives(B)
    r=list(vals[:7]);alpha,beta=vals[7:9];eta,xi,zeta=vals[9:]
    t,u,v=[r[i]for i in i_shared];off=r[i_first_off]
    h=[Z,O/6,eta*t**3,xi*u**3,zeta*v**3]
    stage=[Z,O,t,u,v]
    a1=[O/2,O/2]
    a2=row(stage[:3],t,{2:h[2]})
    def lit(a,x,j):return dot(a,[u**j for u in stage[:len(a)]])-x**(j+1)/(j+1)
    k1=ip([O,t],[O/2,dot(a2,h[:3])/h[2]])
    k3=ip([O,t],[B(Q(3,2)),lit(a2,t,3)/h[2]])
    a3=row(stage[:4],u,{2:h[3],3:h[3]*ev(k3,u)})
    f1=dot(a3,h[:4])-h[3]*ev(k1,u)
    Xh=[x*y for x,y in zip(stage,h)]
    k4=ip([O,t,u],[B(Q(9,5)),lit(a2,t,4)/h[2],lit(a3,u,4)/h[3]])
    gh=ip([O,t,u],[O/2,dot(a2,Xh[:3])/h[2],dot(a3,Xh[:4])/h[3]])
    a4=row(stage,v,{2:h[4],3:h[4]*ev(k3,v),4:h[4]*ev(k4,v)})
    f2=dot(a4,h)-h[4]*ev(k1,v)
    f3=dot(a4,Xh)-h[4]*ev(gh,v)
    Ph=ip(stage,h)
    Px=ip(stage,Xh)
    f4=J(Ph,off)*ev(Px,off)-J(Px,off)*ev(Ph,off)
    X9=[Z]+r+[O]
    oo=[j for j in range(7)if j not in (*i_shared,i_anchor)]
    qa=hull([r[i]for i in oo]);a=r[i_anchor]
    def f0(s):return s*ev(qa,s)
    F1=f0(O)/h[1]
    shapes={}
    for j,i in enumerate(i_shared):
        r0=r[i]
        lam=J(hull(X9[:i+1]+X9[i+2:]))/(r0-a)
        shapes[i]=(F1-f0(r0)/h[j+2])/lam
    x0,x1,x2=[(O-r[i])/(O-a)for i in i_old]
    ea=[rf(e,[x0,x1])for e in eps0]
    aa0=[rf(T,[x0])for T in T0];aa1=[rf(T,[x1])for T in T0]
    w0=[a*shapes[i_old[1]]-b*shapes[i_old[0]] for a,b in zip(aa0,aa1)]
    f5=ea[0]*w0[1]-ea[1]*w0[0]
    fk=[ev([B(a)for a in depth[0]],u)+alpha*ev([B(a)for a in depth[1]],u)+beta*ev([B(a)for a in depth[2]],u)for u in r]
    Fdef=sum((B(a)*prod(x**i for x,i in zip((h[2],t,u,v),ij)) for ij,a in Dpoly),start=Z)
    if not read:return fk+([f1,Fdef,f3-v*f2,f4,f5] if deflated else [f1,f2,f3,f4,f5])
    return dict(f=fk+[f1,f2,f3,f4,f5],nodes=r,h=h,rows=[[Z],a1,a2,a3,a4],
                k1=k1,k3=k3,k4=k4,gh=gh,Ph=Ph,Px=Px,shapes=shapes,oldx=[x0,x1,x2])

CENTER=["0.052678756600738134998506299820224744619759714436438990288169126252954606981315559603071603842904951053211805488534622461","0.166970218937231707107026769917490094554042883087920343375470553885003766495519904873041416513120679322359623716400190887","0.322606682608510536600669091696731489989997785780886349289343009492974157275597754763068415042896892338383028712800906115","0.497608743865129542816834587932441114870073108077788308844882681789485989456497406077834242430986672588872794343021884122","0.673534640839366201142125885947363978118319119407107659454642913755397562682963313737367622397519881931948210388926556026","0.830990099366654545872383564471975435736420438849990430747288260405133165489993829816422792304059330399375261103746026613","0.946707423366469975528703096487958038898435875714769433929145441922335221630871204442139269787088971275316442153421457612","0.008903434415899355933750703725815103212951074645098484071058012496715529987241026687054637681422621090532834093148356160","0.009191897285827284199103930337641267990809590441795729250901455920804452282001682718235319110334474571760271457167644991","26.58905119009064619047945615142939486882015948714909260990883885888926421560627718260022246177221387990057941379384935054","-0.08821032046971190505484577517566286859862241828932672223809533099952458703166458674867324621366914231244708897368401843","0.042617854816285100348712504382420663933468360807580820918840897242758917728646375099978862402421320525994917981140922990"]

from flint import arb,arb_mat,ctx
ctx.dps=240
n=12
def bb(a):
    a=Q(a)
    return arb(int(a.p))/int(a.q)
Z,O=arb(0),arb(1)
def nz(z):
    assert 0 not in z,z
    return z
class Jet:
    def __init__(self,val,d=None):
        self.val=val if isinstance(val,arb) else bb(val)
        self.d=[Z]*n if d is None else d
    @staticmethod
    def cv(x):
        return x if isinstance(x,Jet) else Jet(x)
    def __add__(x,y):
        y=Jet.cv(y)
        return Jet(x.val+y.val,[a+b for a,b in zip(x.d,y.d)])
    __radd__=__add__
    def __neg__(x):return Jet(-x.val,[-a for a in x.d])
    def __sub__(x,y):return x+(-Jet.cv(y))
    def __rsub__(x,y):return Jet.cv(y)+(-x)
    def __mul__(x,y):
        y=Jet.cv(y)
        return Jet(x.val*y.val,[a*y.val+x.val*b for a,b in zip(x.d,y.d)])
    __rmul__=__mul__
    def __truediv__(x,y):
        y=Jet.cv(y); w=x.val/nz(y.val)
        return Jet(w,[(a-w*b)/y.val for a,b in zip(x.d,y.d)])
    def __rtruediv__(x,y):return Jet.cv(y)/x
    def __pow__(x,j):
        if j==0:return Jet(O)
        return Jet(x.val**j,[j*x.val**(j-1)*a for a in x.d])
def jac(xs):
    zz=[Jet(x,[O if i==j else Z for j in range(n)])for i,x in enumerate(xs)]
    oo=system(zz,Jet)
    return arb_mat([q.d for q in oo])
def pnorm(xs):
    return max(abs(x).upper()for x in xs)
center=list(map(bb,CENTER))
R0=jac(center).inv()
R=arb_mat([[R0[i,j].mid()for j in range(n)]for i in range(n)])
I=arb_mat([[O if i==j else Z for j in range(n)]for i in range(n)])
rad=Q(1,10**66)
box=[x+arb(0,bb(rad).upper())for x in center]
q0=I-R*jac(box)
lip=max(sum(abs(q0[i,j]).upper()for j in range(n))for i in range(n))
push=R*arb_mat([[v]for v in system(center,bb)])
assert lip<bb(".01")
assert pnorm([push[i,0]for i in range(n)])+bb(rad)*lip<bb(rad)
print("Twelve-variable deflated real contraction, distinct scalar roots, and nonpolar original rational inputs.",flush=True)


d=system(box,bb,True)
Xr,h,rs=d["nodes"],d["h"],d["rows"]
assert all(bb(".04")<x<bb(".96")for x in Xr) and all(y-x>bb(".1")for x,y in zip(Xr,Xr[1:]))
assert all(0 not in x for x in h[1:])
assert h[3]<bb("-.01")
ev,J,hh,card,ip,row,dot,rf=primitives(bb)
ps=[Z,O]+[Xr[i]for i in i_shared]
r=Xr[i_first_off]
ht,hu,hv=h[2:]
tt,uu,vv=ps[2:]
def gpoly(p,vs):
    return sum(bb(Q(int(c.numerator),int(c.denominator)))*
               prod(x**i for x,i in zip(vs,k))for k,c in p.to_dict().items())
vec=[hu,hv,ht,tt,uu,vv]
D1=de["f1"].n
top=gpoly(D1.derivative("j").derivative("j"),vec)/2
mid=gpoly(D1.derivative("j").subs({"j":0}),vec)
hr=-mid/nz(top)-hu
assert abs(hr-hu).lower()>bb(".001")
assert 0 not in gpoly(de["T0"],[hr,hv,ht,tt,uu,vv])
assert 0 not in gpoly(de["A3"],vec)
err=system(box,bb,True,deflated=False)["f"]
assert all(0 in x and abs(x).upper()<bb("1e-53") for x in err)
print("Guarded resultant restores the literal fourth equation; the other real quadratic root cannot pay the fourth read.",flush=True)
of1=J(d["Ph"],r)/nz(ev(d["Ph"],r))
rr=[J(L,r)-of1*ev(L,r)for L in card(ps)]+[of1]
assert 0 not in of1 and all(0 in dot(rr,[x**j for x in ps+[r]])-r**(j+1)/(j+1) for j in range(5))
assert 0 in dot(rr,h+[Z]) and 0 in dot(rr,[x*a for x,a in zip(ps,h)]+[Z])
assert 0 not in dot(rr,[x*x*a for x,a in zip(ps,h)]+[Z])
print("Four actual nonflat shared rows and the first off row pass every prescribed raw scalar and earlier-mark read.",flush=True)

a=Xr[i_anchor];lam=O-a
x0,x1,x2=d["oldx"]
means=[rf(T,[x0])/nz(d["shapes"][i_old[0]])for T in T0]
def adj(actual,before_pairs,idx):
    targets=[x*d["shapes"][idx]-rf(T,[actual])for x,T in zip(means,T0)]
    return [[rf(e,[c,actual])for e in eps0]for c in before_pairs],targets
r1,b1=adj(x1,[x0],i_old[1])
y1=b1[1]/nz(r1[0][1])
assert 0 not in y1 and 0 in y1*r1[0][0]-b1[0]
r2,b2=adj(x2,[x0,x1],i_old[2])
nz(r2[0][0]*r2[1][1]-r2[0][1]*r2[1][0])
yy=pre["solve"](list(zip(*r2)),b2)
clean=pre["clean"]
m=pre["m"]
c0,h0,g0=[pre[k]for k in ("c","h","g")]
Cc=[lam*bb(x)for x in c0]+[lam*x for x in (x0,x1,x2)]
rows=[[lam*bb(x)for x in p]for p in m["A"]]+[[lam*x for x in p]for p in (
    clean(x0,[],[]),clean(x1,[x0],[y1]),clean(x2,[x0,x1],yy))]
assert all(len(a)==i+1 for i,a in enumerate(rows))
assert min(abs(x-y).lower()for i,x in enumerate(Cc)for y in Cc[:i])>bb(".01")
assert all(0 in sum(a)-x for a,x in zip(rows,Cc))
c1=lambda k:[x**k for x in Cc]
h0=[lam**3*bb(x)for x in h0]+[Z]*3
g0=[lam**5*bb(x)for x in g0]+[Z]*3
rho=[dot(row,c1(6))-x**7/7 for row,x in zip(rows,Cc)]
d0=[x**3*y for x,y in zip(Cc,h0)]
ad=[dot(row,d0)for row in rows]
for f,goal in zip([rho,ad],means):
    assert all(0 in f[i] for i in (0,7))
    for i,j in enumerate(i_old,9):
        assert 0 in f[i]-lam**7*goal*d["shapes"][j]
V=list(zip(*([c1(j)for j in range(8)]+[[x**j*y for x,y in zip(Cc,h0)]for j in range(3)]+[g0])))
decode=lambda w:pre["solve"](V,w)
assert 0 not in decode(d0)[-1]
X9=[Z]+Xr+[O]
w9=[J(p)for p in card(X9)]
assert min(w9)>bb(".01")
Xn=ps+[r]+[Xr[i]for i in range(7)if i not in (*i_shared,i_anchor,i_first_off)]
ii=[0,8]+[i+1 for i in i_shared]+[i_first_off+1]+[i+1 for i in range(7)if i not in (*i_shared,i_anchor,i_first_off)]
wn=[w9[i]/2 if 1<=k<=4 else w9[i] for k,i in enumerate(ii)]
wo=[Z]*12
wo[0]=w9[8]/2
wo[7]=w9[i_anchor+1]
for j,i in enumerate(i_old,9):wo[j]=w9[1+i]/2
assert all(0 in sum(w*(O-x)**k for w,x in zip(wo,Cc))+dot(wn,[x**k for x in Xn])-O/(k+1)
           for k in range(14))
print("All twelve physical old rows, true two-print shared attachment, and exact scalar degree thirteen.",flush=True)


from functools import lru_cache
@lru_cache(None)
def phi_old(tree):
    if not tree:return (O,)*12
    return tuple(prod(x,start=O)for x in zip(*([dot(row,phi_old(u))for row in rows]for u in tree)))
n_old=0
for n0 in range(1,9):
    for tr in pre["old"]["trees"](n0):
        p=phi_old(tr)
        for i in ((0,7,9,10,11) if n0<=7 else (0,7)):
            er=p[i]-Cc[i]**(n0-1)*bb(Q(n0,pre["old"]["den"](tr)))
            assert 0 in er and abs(er).upper()<bb("1e-48")
        n_old+=1
assert n_old==200
print("All 200 original old rooted profiles evaluated on the reconstructed bank.",flush=True)

from math import comb
Xp=[O-x for x in Cc]
def ref(q):
    return [sum((a*comb(k,j)*(-1)**j for k,a in enumerate(q) if k>=j),start=Z)for j in range(len(q))]
def pm(f,g):
    ans=[Z]*(len(f)+len(g)-1)
    for i,u in enumerate(f):
        for j,v in enumerate(g):
            ans[i+j]+=u*v
    return ans
htrue=h+[Z]*3
Tx=[]
pack=[]
for f,mean in zip((rho,ad),means):
    T=ref(decode(f)[:8])
    P8=[hh(Xn[:i]+Xn[i+1:])for i in range(8)]
    L=[J(pm(T,P))for P in P8]
    Bq=hh(Xn[5:])
    co=lam**7*mean
    shift=L[1]+co*ev(Bq,O)/h[1]
    G=[(shift-l)/nz(w*ev(p,x))for l,w,x,p in zip(L,wn,Xn,P8)]
    assert all(0 in dot([w*y*x**j for w,y,x in zip(wn,htrue,Xn)],G)for j in range(3))
    assert all(0 in dot([w*x**j for w,x in zip(wn,Xn)],G)+J([Z]*j+T)for j in range(7))
    assert all(0 in dot([w*x**j for w,x in zip(wo,Xp)],f)+
                    sum(w*x**j*(ev(T,x)+g)for w,x,g in zip(wn,Xn,G))for j in range(7))
    Tx.append(T)
    pack.append(G)
print("Both genuine print cardinal residuals pay their seven physical moments and the three true shared H clock pads.",flush=True)
