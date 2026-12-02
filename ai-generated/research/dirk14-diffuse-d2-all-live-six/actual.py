#!/usr/bin/env python3
"""Exact real field, literal diffuse rows, and true scalar-cardinal read verification."""
from flint import fmpq_poly, fmpq
from rankpath import reduce, g, t, S, Q, ys as shape

R=reduce(13,False)
P,Q0=R["P"],R["Q0"]
rs=S.subresultants(P,Q0,g)
assert [S.degree(p,g)for p in rs]==[3,2,1,0]
fac=[f for f,m in S.factor_list(rs[-1])[1]if S.degree(f,t)==12]
assert len(fac)==1
FF=S.Poly(fac[0],t)
assert FF.is_irreducible and FF.count_roots(Q(".87362"),Q(".87364"))==1
def fpoly(v):return fmpq_poly([fmpq(str(a))for a in v.all_coeffs()[::-1]])
mod=fpoly(FF.monic())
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
def onevar(v):return K(fpoly(S.Poly(v,t)))
L1=S.Poly(rs[-2],g)
ga=-onevar(L1.nth(0))/onevar(L1.nth(1))
def eval_g_t(v):
    def pol(x):
        return sum((K(c)*ga**i*X**j for (i,j),c in S.Poly(x,g,t).terms()),O)
    a,b=S.cancel(v).as_numer_denom()
    return pol(a)/pol(b)
assert ga!=0 and eval_g_t(R["GL"])==0 and eval_g_t(R["RK"])==0
for x in R["m0"].values():assert eval_g_t(x)!=0
print("A real degree-twelve scalar site and live linear subresultant solve both exact original reduced grade-nine gates.")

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

ns=[K(x)for x in R["other"]]+[X]
assert len(ns)==14 and all(x!=y for i,x in enumerate(ns)for y in ns[:i])
rho=[ev(J(hull([y for j,y in enumerate(ns)if j!=i])),I)for i in range(len(ns))]
b=[a/div(x,[y for j,y in enumerate(ns)if i!=j])for i,(x,a)in enumerate(zip(ns,rho))]
assert all(b)
assert all(dot(b,[x**j for x in ns])==I/(j+1)for j in range(14))
defect=dot(b,[x**14 for x in ns])-I/15
assert defect!=0 and defect==-ev(J(hull(ns)),I)

eta=K("4/15")
ys=[K(z)for z in shape]
ii=[find(eta*y,ns)for y in ys]
wn=[b[j]for j in ii]
c=[eta*y/rho[j]for y,j in zip(ys,ii)]
r,u,v,z=ys[2:]
Gn=fit([I,r],[I/6/c[1],ga/c[2]])
gg=[a*ev(Gn,y)for a,y in zip(c,ys)]
assert gg[:3]==[O,I/6,ga]
assert Gn[1]!=0
def scalar(ys,tau):
    return [dot(fit(ys,[K(int(i==j))for j in range(len(ys))]),tau)
         for i in range(len(ys))]
a2=scalar(ys[:3],[r,r*r/2,r**3/3+ga])
hr=dot(a2,gg[:3])-ga/2
assert hr!=0
Hn=scale(mul([-I,I],Gn),hr/((r-1)*ga))
hh=[a*ev(Hn,y)for a,y in zip(c,ys)]
assert hh[:3]==[O,O,hr]
def markrow(i,tau):
    gp=fit(ys[:i+1],gg[:i+1])
    assert gp[-1]!=0
    e=(hh[i]+gg[i]/2-dot(gp[:-1],tau))/gp[-1]
    return scalar(ys[:i+1],[*tau,e])
A=[[O],[I/2,I/2],a2,markrow(3,[u,u*u/2,u**3/3+gg[3]])]
Pj={2:Gn}
for k in range(3,6):
    Pj[k]=fit(ys[1:k+1],[(dot(row,[y**k for y in ys[:j+1]])-ys[j]**(k+1)/(k+1))/c[j]
                           for j,row in enumerate(A[1:k+1],1)])
    if k<5:
        t0=ys[k+1]
        A.append(markrow(k+1,[t0**(j+1)/(j+1)+(c[k+1]*ev(Pj[j],t0)if j>=2 else O)
                             for j in range(k+1)]))
K3=fit([I,r],[K("3/2"),(dot(a2,[y**3 for y in ys[:3]])-r**4/4)/ga])
assert Pj[3]==mul(K3,Gn) # actual third defect has no independently assumed extra direction

raw=[[O]*6 for i in range(6)]
for i,Aa in enumerate(A):
    for j,a in enumerate(Aa):raw[i][j]=eta*wn[i]*a/wn[j]
assert all(raw[i][j]==0 for i in range(6)for j in range(i+1,6))
G=[a*b for a,b in zip(wn,gg)]
H=[a*b for a,b in zip(wn,hh)]
act=lambda f:[dot(Aa,f)/eta for Aa in raw]
assert act(G)==[h+g0/2 for h,g0 in zip(H,G)]
for j in range(6):
    vv=act([a*y**j for a,y in zip(wn,ys)])
    assert vv==[a*(y**(j+1)/(j+1)+(ci*ev(Pj[j],y) if j>=2 else O))
              for a,y,ci in zip(wn,ys,c)]
D3=[a*ci*ev(Pj[3],y)for a,ci,y in zip(wn,c,ys)]
T3={}
for name,v0 in [("YG",[y*a for y,a in zip(ys,G)]),("H",H),("D3",D3)]:
    oo=act(v0)
    assert oo[0]==0
    f=fit(ys[1:],[a/(b*ci)for a,b,ci in zip(oo[1:],wn[1:],c[1:])])
    assert f[4]==0,name
    T3[name]=f

# Assigned weighted cofactor numerators and correct global scalar test budgets.
xs=[x for x in ns if x!=1 and x!=K("2/3")]
assert len(xs)==12
P2h=hull([I,K("2/3")])
paxes=[(Gn,8),(Hn,7),(Pj[3],7),(Pj[4],6),(Pj[5],5)]
for ff,k in paxes:
    vv=[]
    for X0 in xs:
        j=find(X0,ns); vv.append(b[j]*X0/rho[j]*ev(ff,X0/eta))
    if k in (8,7):assert all(vv[i]!=0 for i in range(len(xs))if xs[i]!=0 and
              not (ff is Hn and xs[i]==eta))
    for j in range(k+1):
        assert dot(vv,[ev(P2h,x)*x**j for x in xs])==0
print("All fourteen signed scalar weights live, fourteen exact moments and a strict degree-fourteen scalar defect.")
print("Six literal diffuse-D2 rows pay all 36 raw scalar entries and actual G, YG, H, D3 incoming reads at the stated grades.")
print("The adjusted third and H directions are truly in the two-dimensional span G,YG; no third direction or seventh row is claimed.")
