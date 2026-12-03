#!/usr/bin/env python3
"""Two separately replayable actual h3 fifth contacts in the complete fourth algebra."""
from hashlib import sha256
from pathlib import Path
from os import environ,pathsep
from importlib.util import spec_from_file_location,module_from_spec
from itertools import permutations
from sys import argv
from flint import fmpz_mod_poly_ctx,nmod_poly,fq_default_ctx,fq_default_poly_ctx

assert argv[1:] in (["neutral"],["regular"],["neutral","direct"],["regular","direct"])
mode=argv[1];direct=len(argv)==3
HERE=Path(__file__).resolve().parent
PINS=dict(line.split("\t") for line in (HERE/"PINNED.tsv").read_text().splitlines()[1:])

def pinned(key):
    for root in environ.get("RK_M5_INPUT_ROOTS",str(HERE.parent)).split(pathsep):
        p=Path(root)/key
        if (p/"SHA256SUMS").is_file() and sha256((p/"SHA256SUMS").read_bytes()).hexdigest()==PINS[key]:
            return p
    raise ValueError(("missing exact parent",key))

parent="dirk14-m6-one-two-live-bw-local-saturated-h3-no-unit-fourth-to-fifth"
source=pinned(parent)/"gate.py"
spec=spec_from_file_location("H3PairedFourthAtlas",source)
W=module_from_spec(spec)
saved=argv[:]
try:
    argv[:]=[str(source)]+(["direct"] if direct else [])
    spec.loader.exec_module(W)
finally:
    argv[:]=saved
R=W.load_direct()
add,sub,mul,scale,ev,prim,divmodp,interp=R.add,R.sub,R.mul,R.scale,R.ev,R.prim,R.qr,R.interp

class FourthRing:
    __slots__=("pol","modulus")
    def __init__(self,pol,modulus):self.pol=pol;self.modulus=modulus
    def __call__(self,x):
        if isinstance(x,FourthElem) and x.R is self:return x
        return FourthElem(self,x)

class FourthElem:
    __slots__=("R","v")
    def __init__(self,R,x):
        self.R=R
        self.v=(x if isinstance(x,type(R.modulus)) else
                R.pol(x if isinstance(x,list) else [x]))%R.modulus
    def __bool__(self):return not self.v.is_zero()
    def __add__(self,z):return self.R(self.v+self.R(z).v)
    __radd__=__add__
    def __neg__(self):return self.R(-self.v)
    def __sub__(self,z):return self+-self.R(z)
    def __rsub__(self,z):return self.R(z)+-self
    def __mul__(self,z):return self.R(self.v*self.R(z).v)
    __rmul__=__mul__
    def inv(self):
        d,g,_=self.v.xgcd(self.R.modulus)
        assert d.degree()==0,("nonunit in whole fourth algebra",d)
        w=self.R(g/d[0]);assert (self*w).v==self.R.pol([1]);return w
    def __truediv__(self,z):return self*self.R(z).inv()
    def __rtruediv__(self,z):return self.R(z)*self.inv()

def fifth_field(E,pol,r,A,co):
    x=pol([0,1]); H=r*r-4*r+1; D=(2*r-1)*(2-r)
    assert not (r*(r-1)*(r+1)*H*D*(5*r*r-14*r+5)*A).is_zero()
    s=-r*(r+1)/H
    phi=pol([0,0,r/2,-(1+r)/3,E(1)/4])
    old=pol([r*(1+r)/(5*D),-6*(1-r)**2/(5*D)])
    k=-H/(10*D)
    p4=x*(x-1)*(x-r)*(x-s);h3=p4//x
    ell=1-A*x
    F=pol([c*A**j for j,c in enumerate(co)])
    assert not F(1).is_zero()
    rho=F*(phi(1)/F(1))
    earlier=[E(1),r,s]
    assert all(rho(t)==phi(t) and not (rho(t)*ell(t)).is_zero() for t in earlier)
    I=lambda a:pol([0]+[a[i]/(i+1) for i in range(a.degree()+1)])
    if direct:
        # Build from the actual undivided previous approximate-charge
        # comparison, independently of the simplified cubic.
        raw=p4*(I(phi)-rho*(x-old))+(rho-phi)*(I(p4)-rho*(old-s))
        C4,rem=divmod(-raw,h3*h3)
        assert rem.is_zero()
    else:
        b,rem=divmod(rho-phi,h3);assert rem.is_zero() and b.degree()<=1
        C4=(old-s)*b*b+((1-k)*x-old)*x*b+k*x**3
    assert C4.degree()==3 and not C4[3].is_zero()
    modulus=C4/C4[3]

    G=FourthRing(pol,modulus)

    w=G([E(0),E(1)]);ts=list(map(G,earlier))+[w]
    xi=G(1/A)
    cv=lambda p:[G(p[i]) for i in range(p.degree()+1)]
    Q,L,Old,Ph,P4=map(cv,(rho,ell,old,phi,p4))
    _=1/(w*ev(Q,w)*ev(L,w)*ev(P4,w))
    _=1/(xi*ev(Q,xi))
    assert not ev(L,xi)
    k4=(ev(Q,w)-ev(Ph,w))/ev(P4,w)
    W4=add(Ph,scale(P4,k4));IW4=prim(W4)
    V0=add(sub([G(0),G(1)],Old),scale(sub(Old,[G(s)]),k4))
    assert all(not(ev(IW4,z)-ev(Q,z)*ev(V0,z)) for z in ts)
    p5=mul(P4,[-w,G(1)]);H4=p5[1:]
    assert H4[-1].v==pol([1])
    I5=prim(p5); IX=prim([G(0)]+Q)
    v5=interp(ts,[ev(L,z)*ev(I5,z)/ev(Q,z) for z in ts],direct)
    vx=interp(ts,[ev(L,z)*ev(IX,z)/ev(Q,z) for z in ts],direct)

    if mode=="neutral":
        b=ev(W4,xi)
        c=ev(IW4,xi);d1=xi*ev(Q,xi);d2=ev(p5,xi)
        e1=ev(IX,xi);e2=ev(I5,xi)
        if direct:
            ans=W.det_subsets(G,[[G(0),b,c],[ev(vx,xi),d1,e1],[ev(v5,xi),d2,e2]])
        else:
            ans=(e1*b-c*d1)*ev(v5,xi)-(e2*b-c*d2)*ev(vx,xi)
    else:
        B1=sub(mul(L,IW4),mul(mul(L,Q),V0))
        B2=sub(mul(L,I5),mul(Q,v5))
        if direct:
            full=add(mul(p5,B1),mul(sub(Q,W4),B2))
            C5,rem=divmodp(full,mul(H4,H4));assert not rem
        else:
            c,rc=divmodp(sub(Q,W4),H4);assert not rc and len(c)<=1
            a,ra=divmodp(B1,H4);b,rb=divmodp(B2,H4);assert not ra and not rb
            C5=add([G(0)]+a,mul(c,b))
        D5,e=divmodp(sub(mul(L,IX),mul(Q,vx)),H4);assert not e
        assert len(C5)==len(D5)==4
        _=1/(C5[-1]*D5[-1])
        if direct:
            rows=[[G(0)]*i+C5[::-1]+[G(0)]*(2-i) for i in range(3)]
            rows += [[G(0)]*i+D5[::-1]+[G(0)]*(2-i) for i in range(3)]
            ans=W.det_subsets(G,rows)
        else:
            cub=scale(C5,1/C5[-1]);cols=[]
            for i in range(3):
                _,r=divmodp([G(0)]*i+D5,cub)
                cols.append(r+[G(0)]*(3-len(r)))
            ans=W.det_subsets(G,list(map(list,zip(*cols))))*C5[-1]*C5[-1]*C5[-1]
    assert (ans*(1/ans)).v==pol([1])
    return ans.v

for p in (2591,202751):
    roots=W.fixed_roots(p); dig=sha256(); seen=0
    base=fmpz_mod_poly_ctx(p)
    for t,alpha in permutations(roots,2):
        co=W.f_coeffs(roots,t,alpha,p)
        aps=[W.combine(a,co,p) for a in W.P]; bps=[W.combine(a,co,p) for a in W.R]
        atlas=W.remove((W.res_direct if direct else W.res_fast)(aps,bps,44,p),p)
        c=nmod_poly(atlas,p);prod=nmod_poly([1],p)
        factors=sorted(c.factor()[1],key=lambda z:(z[0].degree(),tuple(int(v) for v in z[0]),z[1]))
        for f,e in factors:
            d=f.degree()
            F=fq_default_ctx(modulus=base([int(v) for v in f]),fq_type="FQ_NMOD",var="r")
            pol=fq_default_poly_ctx(F);r=F.gen()
            a,b=[pol([W.ev(row,r) for row in x]) for x in (aps,bps)]
            assert a.degree()==b.degree()==4
            u=a.gcd(b);assert u.degree()==1
            A=-u[0]/u[1];assert a(A).is_zero() and b(A).is_zero()
            unit=fifth_field(F,pol,r,A,co)
            for j in range(3):
                z=[] if j>unit.degree() else unit[j].to_list()
                z=[int(x) for x in z]+[0]*(d-len(z))
                for b0 in z:dig.update(int(b0).to_bytes(4,"big"))
            prod*=f**e;seen+=d*e
        assert prod==c
    assert seen==480
    print(f"{p}: h3 actual {mode} fifth, 30 ordered pairs, {seen} earlier degrees / {seen*3} full fourth degrees; original restriction unit {dig.hexdigest()}.")
