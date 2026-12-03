#!/usr/bin/env python3
from hashlib import sha256
from pathlib import Path
import sys

base=Path(sys.argv[1]).resolve()if len(sys.argv)==2 else Path(__file__).resolve().parents[1]
pins={
    "dirk14-three-copy-diffuse-generic-regular-sixth-cap":"6f853dde3338bb10305ef870b68ed036dd3a1e8451c3728aba995e7dccd5d9a2",
    "dirk14-three-copy-diffuse-third-pole-cap":"9708a965813f300bc0b5f0c4a49ded190a2c44daf229bced54503571c4ba7991",
}
for name,digest in pins.items():
    d=base/name
    m=(d/"SHA256SUMS").read_bytes()
    assert sha256(m).hexdigest()==digest
    for line in m.decode().splitlines():
        h,file=line.split(maxsplit=1)
        assert sha256((d/file).read_bytes()).hexdigest()==h
src=(base/"dirk14-three-copy-diffuse-generic-regular-sixth-cap"/"replay.py").read_text()
start="from flint import fmpq_mpoly_ctx,fmpq\n"
end="J0=Jstar(p)"
assert src.count(start)==src.count(end)==1
frag=start+src.split(start)[1].split(end)[0]
ns={"isqrt":__import__("math").isqrt,"print":lambda *a,**k:None}
exec(compile(frag,"<pinned first-three rational arithmetic>","exec"),ns)
from flint import fmpq
pr,pt,pu,Z,O,K=map(ns.__getitem__,("pr","pt","pu","Z","O","K"))
add,sc,sub,mul,val,J,sh,hull,dot,lit,taps=map(ns.__getitem__,("add","sc","sub","mul","val","J","sh","hull","dot","lit","taps"))
def unit(a,b):
    q,r0=divmod(a,b)
    assert q and q.is_constant() and not r0

# Regular third row: clear its actual live height before taking a norm.
Phi=ns["g"]*(ns["SC"](sh(ns["p"]))[0]-ns["m1"][0])
D10=pr**3*(pr-2)*(pu-1)+(12*pr*pt-6*pt)*(pu-pr)
safe=pt*pr*(pr-1)**2*(pu-1)*(pr-pu)*D10
for a in (Phi.a,Phi.b):assert not (safe%a.d)
norm=Phi.a*(Phi.a-ns["l"]*Phi.b)+ns["c"]*Phi.b*Phi.b
F13=pr**3+pr**2*pu-6*pt*(pu+1)
unit(norm.n,(pr-6*pt)*(pr**2-6*pt)**2*(pr**3-6*pt)**2*F13*pu**6)
unit(norm.d,pt*pr*(pr-1)**4*D10**2)
print("The original origin YG guard leaves three monomial matches or the exact nonmatched F13 polynomial.")

r,u=K(pr),K(pu)
def setup(t):
    a=(r**3/6-t)/(r-1);b=(r**3/3-r*r/2+t)/(r*(r-1))
    d3=lit([O,r],[3*O/2,(a+b*r**3-r**4/4)/t])
    m0=lit([O,r],[O/2,a/(6*t)+b])
    return a,b,d3,m0
def raw(t,k):
    a,b,d3,m0=setup(t)
    X=[Z,O,r,u];G=[Z,O/6,t,k]
    R0=[r-a-b,a,b]
    R1=taps(X,[u,u*u/2,u**3/3+k,u**4/4+k*val(d3,u)])
    d4=lit(X[1:],[9*O/5,(dot(R0,[x**4 for x in X])-r**5/5)/t,
                     (dot(R1,[x**4 for x in X])-u**5/5)/k])
    m1=lit(X[1:],[O/2,dot(R0,[x*g for x,g in zip(X,G)])/t,
                     dot(R1,[x*g for x,g in zip(X,G)])/k])
    P=lit(X,G)
    def SC0(f):return f[2]+f[3]*val(d3,Z)+f[4]*val(d4,Z)
    return (dot(R1,G)-k*val(m0,u),SC0(hull(X)),SC0(sh(P))-val(m1,Z),
            R1[-1],d3)
F3=hull([Z,O,r])

# Matched monomials, with an actual departure at the third proper row.
for m in (1,2,3):
    t=r**m/6
    a,b,d3,m0=setup(t)
    diag=u/(m+1)
    k=(diag*val(F3,u)-val(J(F3),u))/(val(d3,u)-1-r)
    E,T,S,di,_=raw(t,k)
    assert not E and di==diag
    if m==1:
        unit(S.n,pr*pu*(pr+3*pu+1)*(pr+1)**2)
        spec=K(k.n.subs({"r":-1}),k.d.subs({"r":-1}))
        assert spec==u**3/6
    elif m==2:
        unit(S.n,pr**2*pu**2)
    else:
        unit(S.n,pr*(pr+1)*pu**2)
        spec=K(k.n.subs({"r":-1}),k.d.subs({"r":-1}))
        assert spec==u/6
print("Departing matched profiles fail the origin mark or remain matched to a second monomial.")

# The nonmatched F13 branch is tested as original raw equations, not via a
# conjugate branch, a singular norm, or a special choice of third root.
t=r*r*(r+u)/(6*(u+1));k=K(pt)
E,T,S,_,d3=raw(t,k)
A=r*u**2+u**3-6*k*(r+1)
E1=12*k*r*u+12*k*r-6*k*u**3-6*k*u**2+r*u**4-5*r*u**3+u**5+u**4
S1=30*k*r*u+30*k*r-18*k*u**3-18*k*u**2+3*r*u**4-13*r*u**3+3*u**5+3*u**4
assert E==-A*E1/(72*u*(r-u)*(r+u)*(u-1)*(u+1))
assert S==-r*A*S1/(360*k*(r-u)**2*(r+u)*(u-1)**2*(u+1))
unit(E1.n.resultant(S1.n,1),pr*pu**3*(pr-pu)*(pu-1)*(pu+1))
kk=u*u*(r+u)/(6*(r+1))
E,T,S,_,_=raw(t,kk)
assert not E and not S
unit(T.n,pr*pu*(pr+pu+1))
print("Nonmatched F13 forces either a collision or r+u+1=0, which is the linear match.")

# Genuine third scalar pole: retain the original linear third-height read.
t=r**3*(r-2)*(u-1)/(6*(r-u)*(2*r-1))
a,b,d3,m0=setup(t)
assert val(d3,u)==1+r
p0=lit([Z,O,r],[Z,O/6,t])
di=val(J(F3),u)/val(F3,u)
b0=val(J(p0),u)-di*val(p0,u)
b1=p0[2]+di-val(m0,u)
k=-b0/b1
E,T,S,_,_=raw(t,k)
assert not E
M1=pr*pr*pu-pr*pr-pr*pu-pr+pu; M2=pr*pu-3*pr+pu; M3=2*pr-3*pu+2
unit(S.n,pu*(pu**2-2*pr)*M1*pr**2*M2**2*M3**2)
unit(T.n.resultant(S.n,2),(pr**2+1)**2*(2*pr**2+7*pr+2)**2*(pr+1)**6*(pr-2)**18*(2*pr-1)**18*pr**31)
print("Third leading zero: direct two-contact resultant rules out the remaining positive-r candidate.")
