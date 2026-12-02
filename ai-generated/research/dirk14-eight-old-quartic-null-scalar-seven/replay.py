#!/usr/bin/env python3
"""A genuine quartic old orientation with a guarded scalar rule and seven reverse rows."""
import sys
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
from math import prod
from pathlib import Path
from flint import arb as A, arb_mat as Mat, arb_poly as Poly, ctx
from sympy import Poly as SP, Rational as Q, diff, jacobi, symbols

base=Path(__file__).resolve().parents[1]
leaf=base/"dirk14-eight-old-quartic-nonpromoting-single"
pin=leaf/"SHA256SUMS"
assert sha256(pin.read_bytes()).hexdigest()=="3dd898cfb2f9e6fb265b6feb66c24cc648fd5c513303c92b036da393408b2d5a"
for line in pin.read_text().splitlines():
    h,f=line.split(maxsplit=1)
    assert sha256((leaf/f).read_bytes()).hexdigest()==h
def load(p,name):
    s=spec_from_file_location(name,p)
    m=module_from_spec(s);s.loader.exec_module(m)
    return m

bank=load(leaf/"replay.py","quartic_validation")
prevsrc=base/"dirk13-eighteen-repeated-pair-real"
p0=prevsrc/"SHA256SUMS"
assert sha256(p0.read_bytes()).hexdigest()=="3325a8045e5e9b43a17411c1ea907352a94d96db9f9513b5647724bfd12bc602"
for line in p0.read_text().splitlines():
    h,f=line.split(maxsplit=1)
    assert sha256((prevsrc/f).read_bytes()).hexdigest()==h
sys.path.insert(0,str(prevsrc))
prev=load(prevsrc/"replay.py","known_seven_rows")
ctx.dps=210
Z,O=A(0),A(1)
X=Poly([Z,O])
b=lambda q:A(str(q))
hull=Poly.from_roots
moment=lambda p:p.integral()(O)
dot=lambda a,b:sum((x*y for x,y in zip(a,b)),Z)
def nz(v):
    assert 0 not in v,v
    return v
def sign(v):return 1 if v>0 else -1 if v<0 else 0
def sep(xs):
    for i,v in enumerate(xs):
        for u in xs[:i]:nz(v-u)
def real(e):
    if e.is_Rational:return b(e)
    if e.is_Add:return sum((real(t) for t in e.args),Z)
    if e.is_Mul:return prod((real(t) for t in e.args),start=O)
    if e.is_Pow:
        rhs=e.exp
        if rhs==Q(1,2):
            p=real(e.base);assert p>0
            return p.sqrt()
        if rhs.is_Integer:
            return real(e.base)**int(rhs)
    raise ValueError(e)

def root(p,l,r,nd):
    l,r=map(Q,(l,r));sl=sign(p(b(l)))
    assert sl*sign(p(b(r)))==-1
    while r-l>Q(1,10**nd):
        m=(r+l)/2;pm=sign(p(b(m)));assert pm
        if pm==sl:l=m
        else:r=m
    box=b(l).union(b(r))
    nz(p.derivative()(box))
    return box

def old_scale():
    L,z,a,c,h,rows,D,U,U8,sigma,F,p0=bank.build(-1)
    S=sigma.ring;X0=S.gens[0]
    ev=lambda q,x:bank.ev(q,x,L.one)
    J=lambda p:S.from_dict({(k+1,):u/(k+1) for (k,),u in p.items()})
    af=nz(real(L.to_sympy(a)))
    a0=ev(p0,a);assert a0
    for p in U:
        q=p-ev(p,a)/a0*p0
        ell1,ella=ev(J(q),L.one),ev(J(q),a)
        if ell1 or ella:break
    assert ell1 and ella
    foot=nz(real(L.to_sympy(ella/(a*ell1))))
    assert af**6<foot<1
    q=symbols("q")
    Gj=SP(jacobi(6,1,1,2*q-1),q).monic()
    J6=SP(jacobi(6,0,2,2*q-1),q).monic()
    assert SP(-diff((1-q)*Gj.as_expr()/7,q),q)==J6
    G=Poly([b(Gj.nth(i)) for i in range(7)])
    shifted=Poly([G[i]*af**i for i in range(7)])
    s=root(G*foot-shifted,"-.265","-.264",94)
    assert s<0 and 0<af<1
    bx,ax=1-s,1-af*s
    assert 1<ax<bx
    nz(G(s));nz(G(af*s))
    print("Strict unique negative old orientation: both true primitive feet live, with 1 < X* < X_b.")
    return s,af,ax,bx,L,z,c,D,sigma,F

def inherited():
    a=prev.a
    Y=[Z,O,b(a.r),O,b(a.u),b(a.z),prev.v]
    gg=[Z,b(a.g1),Z,b(a.g2),Z,Z,Z]
    hh=[Z,Z,b(a.hr),b(a.hd),b(a.hu),prev.hz,prev.hv]
    B,Q0,C,R=map(Poly,(prev.B,prev.T,prev.C,prev.R))
    target=lambda t,g,h:[t,t*t/2,t**3/3+g,t**4/4+b(Q(3,2))*g+prev.lam*h,
           t**5/5+b(Q(9,5))*g+B(t)*h,t**6/6+2*g+C(t)*h,
           g/2+h,Q0(t)*h,R(t)*h]
    ff=[[t**j for t in Y] for j in range(6)]+[gg,hh,[x*u for x,u in zip(Y,hh)]]
    aa=[[b(q.expand().coeff(a.k,0))+b(q.expand().coeff(a.k,1))*prev.hz
         for q in r][:j+1] for j,r in enumerate(a.rows)]
    aa+=[prev.sol(ff[:7],target(Y[-1],gg[-1],hh[-1])[:7])]
    assert [len(r) for r in aa]==list(range(1,8))
    assert all(0 in dot(r,f)-u for r,t,g,h in zip(aa,Y,gg,hh) for f,u in zip(ff,target(t,g,h)))
    print("All 63 original low scalar and marked reads on seven physical reverse rows.")
    return Y,gg,hh,aa

def attach(s,af,ax,bx,L,z,c,D,sigma,F):
    Y,H=prev.Ypre,prev.Gpre
    W=hull([Z,O,bx,ax])
    I=[moment(W*X**j) for j in range(10)]
    gram=Mat([[I[i+j] for j in range(4)] for i in range(4)])
    nz(gram.det())
    inv=gram.inv()
    base=list(inv*Mat([[-I[i+4]] for i in range(4)]))
    c0,c1=[nz(-I[i+4]-dot(I[i:i+4],base)) for i in (4,5)]
    assert c0>0
    S,T=[list(inv.transpose()*Mat([[m] for m in I[j:j+4]])) for j in (4,5)]
    ell=[x/(nz(h)*prod(nz(x-y) for j,y in enumerate(Y) if j!=i))
        for i,(x,h) in enumerate(zip(Y,H))]
    mu=[dot(ell,[x**j for x in Y]) for j in range(6)]
    A0=Poly([x*y for x,y in zip(S,mu[:4])]+[-mu[4]])
    A1=Poly([x*y for x,y in zip(T,mu[:4])]+[Z,-mu[5]])
    eta=root(A0*c1-A1*c0,".2745",".2747",68)
    coeff=nz(c0/nz(A0(eta)))
    p=list(inv*Mat([[coeff*mu[j]*eta**j] for j in range(4)]))
    L4=Poly([x+y for x,y in zip(base,p)]+[O])
    nodes=[eta*t for t in Y]
    roots=[root(L4,l,r,46) for l,r in (
        (".093",".095"),(".310",".312"),(".594",".596"),(".854",".855"),
    )]
    assert all(0<t<1 for t in roots)
    E=hull(nodes);Om=W*E*L4
    assert all(0 in moment(W*L4*X**j)-coeff*eta**j*mu[j] for j in range(6))
    assert 0 in moment(Om)
    allx=[Z,*nodes,*roots,ax,bx,O]
    assert len(allx)==13;sep(allx)
    num=[];mass=[]
    for i,x in enumerate(allx):
        v=hull(allx[:i]+allx[i+1:])
        m=nz(moment(v));num.append(m)
        mass.append(nz(m/nz(v(x))))
    assert all(0 in dot(mass,[x**j for x in allx])-O/(j+1) for j in range(14))
    U=nz(eta**3*coeff)
    heights=[Z]+[nz(allx[i]*U/num[i]) for i in range(1,11)]
    assert all(0 in a-b for a,b in zip(heights[1:6],H))
    B2=hull([O,bx])
    assert all(0 in dot([w*h for w,h in zip(mass[:11],heights)],
                         [B2(x)*x**j for x in allx[:11]]) for j in range(9))
    assert all(0 not in p for p in (mass[1]/2,*mass[2:]))
    # Fix the largest unspent filler as the second-forward new clock.
    # It is not part of the seven paid reverse rows.
    xnext=roots[-1]
    cnext=(1-xnext)/s
    assert cnext<0
    evc=lambda p,y:sum((real(L.to_sympy(u))*y**j for (j,),u in p.items()),Z)
    sy=nz(evc(sigma,cnext))
    d2=nz(evc(F,cnext)/sy)
    assert d2.is_finite()
    assert 0 in evc(sigma,af) and 0 in evc(F,af)
    sides=([b("1/10")],[b("1/7"),d2])
    D0=[[real(L.to_sympy(q)) for q in row] for row in D]
    for x,nrow in zip((af,cnext),sides):
        rem=[x**(j+1)/(j+1)-dot(nrow,[t**j for t in (af,cnext)]) for j in range(5)]
        physical=[s*dot(rem,col) for col in zip(*D0)]+[s*y for y in nrow]
        assert 0 in sum(physical,Z)-s*x
        assert 0 in dot(nrow,[evc(sigma,t) for t in (af,cnext)])-evc(F,x)
        assert all(q.is_finite() for q in physical)
    sep([*map(lambda x:real(L.to_sympy(x)),list(set(c))),af,cnext])
    print("Guarded degree-five scalar equation and four simple interior fillers.")
    print("Thirteen distinct scalar sites of exactness at least thirteen; fourteen nonzero physical shares, constant cofactor, second-forward restore pivot live.")
    return s,eta,roots,allx,mass,heights

if __name__=="__main__":
    e=old_scale()
    Y,g,h,rows=inherited()
    attach(*e)
