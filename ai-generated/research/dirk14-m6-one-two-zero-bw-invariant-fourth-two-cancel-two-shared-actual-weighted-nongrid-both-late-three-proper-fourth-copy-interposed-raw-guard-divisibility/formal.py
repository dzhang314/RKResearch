#!/usr/bin/env python3
"""Characteristic-zero divisibility of the lower projection by all 80 guard degrees."""
from hashlib import sha256
from json import loads
from os import environ,pathsep
from pathlib import Path
from sys import argv
assert argv[1:] in ([],['direct'])
here0=Path(__file__).resolve().parent
roots0=tuple(Path(r).resolve() for r in environ.get('RK_M5_INPUT_ROOTS',str(here0.parent)).split(pathsep))
pins0=dict(t.split('\t') for t in (here0/'PINNED.tsv').read_text().splitlines()[1:])
def locate(s):
    n,d=next((n,d) for n,d in pins0.items() if n.endswith(s))
    return next(r/n for r in roots0 if (r/n/'SHA256SUMS').is_file() and
                sha256((r/n/'SHA256SUMS').read_bytes()).hexdigest()==d)
laur=locate('-fourth-copy-interposed-monic-rate-projection')/'gate.py'
raw=laur.read_text()
assert raw.count('\ndef paid_lead():')==1
raw=raw.split('\ndef paid_lead():')[0].replace(
    'here=Path(__file__).resolve().parent','here=Path('+repr(str(laur.parent))+')')
exec(compile(raw,str(laur),'exec'))
Base=loads((locate('-fourth-copy-interposed-basepoint-local-debit-repair')/'base-cubic.json').read_text())

def choose(names):
    global C,b,c
    C=fmpq_mpoly_ctx.get(names)
    b,c=map(K,C.gens()[:2])
    return tuple(map(K,C.gens()[2:]))
def invalue(key,U,V,Z):
    return sum(coeff(n,d)*b**i*c**j*U**k*V**l*Z**m for (i,j,k,l,m),n,d in tables[key])
def fcoeff(key,u):
    j=3 if key=='F' else 4
    s=[K(0)]*3
    for ix,num,den in tables[key]:
        i,k,m,_,_=ix
        s[ix[j]]+=coeff(num,den)*b**i*c**k*u**m
    return s
def root_taylor(which,u,start,n,scale=(0,0)):
    u=S(u)+S({1:K(1)})
    s=[S(0) for _ in range(3)]
    for (i,j,a,v,z),num,den in tables[which]:
        k=v if which=='F' else z
        s[k]+=S(coeff(num,den)*b**i*c**j)*u**a
    s=[pp.shift(scale[0]+scale[1]*i) for i,pp in enumerate(s)]
    assert all(i>=0 for r in s for i in r.a)
    def val(zz,k):return sum((pp*zz**i).at(k) for i,pp in enumerate(s))
    assert val(S(start),0)==K(0)
    slope=sum(i*s[i].at(0)*start**(i-1) for i in (1,2))
    assert slope!=K(0)
    ans={0:start}
    for k in range(1,n+1): ans[k]=-val(S(ans),k)/slope
    return S(ans,n+1).shift(scale[1])
def order(q,g,want):
    if not direct:
        pp=resultant(q,g,2,3)
        assert pp.prec is None or pp.prec>=want
        assert pp.ord() is None or pp.ord()>=want
    else:
        q0,q1,q2=(q[k] for k in range(3));b0,b1,b2,b3=(g[k] for k in range(4))
        A=q2*q2*b1-q2*q0*b3-q2*q1*b2+q1*q1*b3
        E=q2*q2*b0-q2*q0*b2+q1*q0*b3
        N=A*A*q0-A*E*q1+E*E*q2
        assert q2.a
        w=want+2*q2.ord()
        assert N.prec is None or N.prec>=w
        assert N.ord() is None or N.ord()>=w
def zero(x):
    return x.prec is None and not x.a
def check_zero_below(x,k):
    assert x.prec is None or x.prec>=k
    assert not any(i<k for i in x.a)
def co(P,j,r):
    return C.from_dict({tuple(v if i!=j else 0 for i,v in enumerate(ix)):w
                        for ix,w in P.to_dict().items() if ix[j]==r})
def premainder(P,F,j):
    f=F.degrees()[j]
    lead=co(F,j,f)
    vv=C.gens()[j]
    while not P.is_zero() and P.degrees()[j]>=f:
        u=P.degrees()[j]
        P=lead*P-co(P,j,u)*vv**(u-f)*F
    return P

UU,VV,zz=choose(('b','c','U','V','z'))
Q,B0=poly(S(UU),S(0),S(zz))
for x in (K(1),b):
    assert zero(Q(S(x))) and zero(B0(S(x)))
F=invalue('F',UU,VV,zz)
assert F.d==1
for i,x in enumerate((K(1),b,c)):
    _,BB=poly(S(UU),S(VV),S(x))
    for j in range(4):
        w=BB[j].at(0)
        if i<2: assert w==K(0)
        else: assert premainder(w.n,F.n,3).is_zero()
print("Exact V=0 two-root rank and all three proper-clock coefficient cancellations verified.",flush=True)

theta,=choose(('b','c','z'))
t=S({1:K(1)})
u=K(0);vsecond=c*(b-c)*(b-2*c)/(6*(b-1)*(b-2))
for start,cut in ((K(0),9),(vsecond,2)):
    q,g=poly(t,root_taylor('F',u,start,4),S(theta))
    order(q,g,cut)
assert fcoeff('F',u)[2]!=K(0)

u=b**3*(b-2)*(c-1)/(6*(2*b-1)*(b-c))
f0,f1,f2=fcoeff('F',u)
U1=K(0)
for (i,j,m,v,z),num,den in tables['F']:
    if v==2 and m>=1:U1+=m*coeff(num,den)*b**i*c**j*u**(m-1)
assert f2==K(0) and f1!=K(0) and U1!=K(0)
q,g=poly(S(u)+t,root_taylor('F',u,-f1/U1,1,(1,-1)),S(theta))
for k in range(3):check_zero_below(q[k],-1)
for k in range(4):check_zero_below(g[k],-4)
assert all(q[k].prec is None or q[k].prec>=1 for k in range(3))
assert all(g[k].prec is None or g[k].prec>=-2 for k in range(4))
qc,gc=q(S(c)),g(S(c))
assert qc.at(-1)==gc.at(-4)==K(0)
dxq=sum(j*c**(j-1)*q[j].at(-1) for j in range(1,3))
dxg=sum(j*c**(j-1)*g[j].at(-4) for j in range(1,4))
assert dxq!=K(0) and gc.at(-3)*dxq-qc.at(0)*dxg==K(0)
_ = root_taylor('F',u,K(0),1,(1,-1))
print("Exact U=0 orders at least 9+2 and the marked c-root's two L-pole contacts verified.",flush=True)

for k,n in ((2,2),(3,3)):
    u=b**k/6;v=c**k/6
    assert fcoeff('F',u)[2]!=K(0) and fcoeff('R',u)[2]!=K(0)
    _,g=poly(S(u)+t,root_taylor('F',u,v,n-1),root_taylor('R',u,K(0),n-1))
    for j in range(4):check_zero_below(g[j],n)
u=b*b*(b+c)/(6*(c+1));v=c*c*(b+c)/(6*(b+1))
assert invalue('F',u,v,K(0))==K(0) and invalue('R',u,v,K(0))==K(0)
fc=fcoeff('F',u);rc=fcoeff('R',u)
assert fc[2]!=K(0) and rc[2]!=K(0) and fc[1]+2*fc[2]*v!=K(0) and rc[1]!=K(0)
_,g=poly(S(u),S(v),S(0))
assert all(zero(g[j]) for j in range(4))
print("Exact three zero-clock contributions of orders at least 4, 6 and 2 verified.",flush=True)

r,=choose(('b','c','s'))
chi=(2*r**3-3*(1+b+c)*r*r+5*(b+c+b*c)*r-10*b*c).n
pr=(K(1),b,c)
m=tuple((-3*r*r+5*(u+v)*r-10*u*v)/(s*(s-u)*(s-v))
         for i,s in enumerate(pr) for u,v in (tuple(w for j,w in enumerate(pr) if i!=j),))
u=-(c-1)*m[0]/(6*(c-b)*m[1]);v=(b-1)*m[0]/(6*(c-b)*m[2])
for ss in ('F','R'):
    assert (invalue(ss,u,v,r).n%chi).is_zero()
_,g=poly(S(u),S(v),S(r))
assert all((g[j].at(0).n%chi).is_zero() for j in range(4))
print("All four cleared B coefficients vanish on the exact auxiliary S0 cubic branches.",flush=True)

from flint import fmpz_mod_poly_ctx
p=202751; b0,c0=12,23; P=fmpz_mod_poly_ctx(p); t=P.gen()
def Zval(x):
    return sum(num*pow(den,-1,p)*pow(b0,i,p)*pow(c0,j,p)*pow(x,z,p)*t**u
               for (i,j,u,v,z),num,den in tables['R'])
S0=sum(num*pow(den,-1,p)*pow(b0,i,p)*pow(c0,j,p)*t**u for (i,j,u,v,z),num,den in Base)
L=b0**3*(b0-2)*(c0-1)-6*(2*b0-1)*(b0-c0)*t
LL=b0*(2*b0-c0)*(b0-c0)-6*(c0-1)*(c0-2)*t
assert [r.degree() for r in (t,L,LL,Zval(1),Zval(b0),Zval(c0),S0)]==[1,1,1,2,3,3,3]
for i,x in enumerate((t,L,LL)):
    for y in (t,L,LL)[:i]:assert x.gcd(y).degree()==0
G=t*L*LL*Zval(1)*Zval(b0)*Zval(c0)
for r in (6*t-b0*b0,6*t-b0**3,6*(c0+1)*t-b0*b0*(b0+c0),S0):
    assert G.gcd(r).degree()==0
    G*=r
print("All independently combined rate factors have the verified generic coprime guards.",flush=True)

