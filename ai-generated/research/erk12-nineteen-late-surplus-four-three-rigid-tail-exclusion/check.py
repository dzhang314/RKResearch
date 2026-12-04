"""Real isolations and all primitive obstructions, using outward dyadic bounds only."""
from contextlib import redirect_stdout
from io import StringIO
from runpy import run_path
from collections import Counter
from itertools import combinations
from pathlib import Path
from math import isqrt
import sys

SOURCE=Path(__file__).resolve().parent.parent/"erk12-nineteen-late-surplus-four-three-real-inlet-census"/"check.py"
if len(sys.argv)==2: SOURCE=Path(sys.argv[1])
with redirect_stdout(StringIO()):
    actual=run_path(str(SOURCE))
DEN=1<<220
class I:
    __slots__=("a","b")
    def __init__(self,a,b):
        assert a<=b
        self.a,self.b=a,b
    def __add__(x,y):
        y=iv(y);return I(x.a+y.a,x.b+y.b)
    __radd__=__add__
    def __neg__(x): return I(-x.b,-x.a)
    def __sub__(x,y): return x+(-iv(y))
    def __rsub__(x,y):return iv(y)+(-x)
    def __mul__(x,y):
        y=iv(y);p=[x.a*y.a,x.b*y.a,x.a*y.b,x.b*y.b];return I(min(p)//DEN,-((-max(p))//DEN))
    __rmul__=__mul__
    def __truediv__(x,y):
        y=iv(y);nz(y)
        return x*I((DEN*DEN)//y.b,-((-DEN*DEN)//y.a))
    def __rtruediv__(x,y):return iv(y)/x
    def __pow__(x,n):
        assert isinstance(n,int) and n>=0
        if n==0:return iv(1)
        if n==1:return x
        a=x**(n//2);return a*a if n%2==0 else a*a*x
    def sign(x):return 1 if x.a>0 else -1 if x.b<0 else 0 if x.a==x.b==0 else None
    def mid(x):return (x.a+x.b)//2
    def __repr__(x):return f"[{x.a/DEN:.12g},{x.b/DEN:.12g}]"
def iv(v):
    if isinstance(v,I):return v
    assert isinstance(v,int)
    return I(v*DEN,v*DEN)
def point(raw):return I(raw,raw)
def nz(x):
    assert x.sign() in [-1,1],x
    return x.sign()
def sep(seq):
    for a,b in combinations(seq,2):nz(iv(a)-iv(b))
def pp(cs,x):
    out=iv(0);x=iv(x)
    for c in cs:out=out*x+c
    return out
def rootquad(a,b,c):
    nz(a)
    d=b*b-4*a*c
    if nz(d)<0:return []
    r=I(isqrt(d.a*DEN),isqrt(d.b*DEN)+1)
    rs=sorted([(-b-r)/(2*a),(-b+r)/(2*a)],key=lambda q:q.a)
    sep(rs);return rs
def one_root(cs,l,r,bits):
    # l,r are exact points in integer units of 2^-220.
    lo=nz(pp(cs,point(l)));assert nz(pp(cs,point(r)))==-lo
    while r-l>1<<(220-bits):
        for m in [(l+r)//2,(5*l+3*r)//8,(3*l+5*r)//8]:
            sg=pp(cs,point(m)).sign()
            if sg is None:continue
            if sg==0:return point(m)
            if sg==lo:l=m
            else:r=m
            break
        else:raise AssertionError(("insufficient root precision",bits,cs,point(l),point(r)))
    return I(l,r)
def allroots(cs,bits=86):
    """Critical points partition the real line; a zero at any critical point would stop the check."""
    n=len(cs)-1
    if n==2:return rootquad(*cs)
    assert n in (3,4)
    a=cs[0];nz(a)
    cr=allroots([(n-i)*c for i,c in enumerate(cs[:-1])],bits+8)
    # Cauchy's bound; endpoint signs checked again below.
    bd=3+max(max(abs(v.a),abs(v.b)) for v in cs[1:])//min(abs(a.a),abs(a.b))
    for u in cr:nz(pp(cs,u))
    ep=[-bd*DEN]+[u.mid() for u in cr]+[bd*DEN]
    assert ep==sorted(ep) and len(set(ep))==len(ep)
    out=[]
    for l,r in zip(ep,ep[1:]):
        if nz(pp(cs,point(l)))!=nz(pp(cs,point(r))):
            out.append(one_root(cs,l,r,bits))
    sep(out);return out
def interp(xs,ys,x):
    x=iv(x);out=iv(0)
    for k,v in enumerate(ys):
        v=iv(v)
        for j,y in enumerate(xs):
            if j!=k:v=v*(x-y)/(xs[k]-y)
        out+=v
    return out
def shiftcritical(cs,roots,bits):
    # The three brackets have opposite signs, exhausting degree three.
    crit=[5*cs[0],4*cs[1],3*cs[2],2*cs[3]]
    ep=[0]+[u.mid() for u in roots]
    return [one_root(crit,l,r,bits)/2 for l,r in zip(ep,ep[1:])]
def from_r(r):
    return I((DEN*r.lo).__floor__(),(DEN*r.hi).__ceil__())
fixed=list(map(from_r,actual["fixed"]))
H=lambda x:x*x*(2-x)
W0=lambda x:-(x**3)*(3*x*x-15*x+20)/12
W1=lambda x:(14-3*x*x-3*x)/12
h=lambda x:(x-1)*(3*x-7)/(3*(2-x))
def moments(x):
    return (x**5/5-x**4+4*x**3/3,x**6/6-4*x**5/5+x**4,x**4*((x-3)**2+1)/30)
counts=Counter()
signs=Counter()
for ids in combinations(range(5),2):
    rs=[root for i,root in enumerate(fixed) if i not in ids]
    a,b,c=rs
    p2=-a-b-c;p1=a*b+a*c+b*c;p0=-a*b*c
    rev=[iv(1),p2,p1,p0]
    fwd=[iv(-1),3+p2,-(3+2*p2+p1),pp(rev,1)]
    reg=shiftcritical(rev,rs,130)
    halves=shiftcritical(fwd,[1-r for r in rs[::-1]],125)
    for ti,t in enumerate(reg):
        one=pp(rev,t); T=-4*one
        aa=t**3;bb=p2*t*t
        if not rootquad(aa+one,aa+bb-one,-p0):continue
        counts["reverse"]+=1
        beta=1-2*t
        nz(beta); nz(T);nz(pp(rev,2*t));nz(pp(rev,2*t)-T)
        f3,f2,f1,f0=fwd
        quart=[2*beta**2*f3,beta**2*(2*f2-beta*f3)-T,beta**2*(2*f1-beta*f2),beta**2*(2*f0-beta*f1),-beta**3*f0]
        places=[(3,[beta]),(6,allroots(quart)),(8,halves)]
        for k,ss in places:
            for s in ss:
                nz(s);w3=T if k==3 else pp(fwd,s);nz(w3)
                pc=[f3*s**3/w3,f2*s**2/w3,f1*s/w3,f0/w3]
                P=lambda y:pp(pc,y)
                pA,pB,pC,pD=pc
                D=beta/s; vD=T/w3;p2v=P(2)
                nz(P(D)-vD)
                if k==3:
                    roots_all=allroots([pA+1,pB-2,pC,pD],77)
                    pairs=list(combinations(roots_all,2))
                elif k==6:
                    # D is the nonmodel clock, the other harmonic clock is a root of the quadratic.
                    sep([D,0,1,2])
                    RR=rootquad(pA+1,pA+pB-1,-pD)
                    pairs=[(D,y) for y in RR]
                else:
                    sep([D,0,1,2])
                    RR=rootquad(pA+1,pA+pB-1,-pD)
                    pairs=[RR] if RR else []
                for S,R in pairs:
                    sep([0,1,2,S,R])
                    if k!=6 and k!=3:sep([D,S,R])
                    nz(p2v);nz(p2v+4)
                    W2=-(4+p2v)/(3*p2v)
                    u4=4*W2/(p2v+4)
                    if k==3:
                        L=lambda y:interp([iv(2),S,R],[W2,h(S),h(R)],y)
                        base=-L(1)
                    elif k==6:
                        L=lambda y:interp([iv(1),iv(2),R],[iv(0),W2,h(R)],y)
                        base=vD*(h(D)-L(D))
                    else:
                        L=lambda y:interp([iv(1),S,R],[iv(0),h(S),h(R)],y)
                        # Mathematical equality L(2)=W2 was used to derive the critical condition.
                        assert (L(2)-W2).sign() not in (-1,1)
                        base=W0(D)+(W1(D)-L(D))*vD
                        nz(4*pA-3*p2v)
                        x8=-pD/(4*pA-3*p2v)
                        sep([x8,0,1,2,S,R,D])
                    counts["pairs",k]+=1
                    for failed in ids:
                        e=(1-fixed[failed])/s
                        nz(e)
                        for old in ([8,9] if k==8 else [k]):
                            cost=base
                            if old==9:
                                M0,M1,M2=moments(e)
                                den=M1-x8*M0;nz(den)
                                cost+=5*M2*(D-x8)*(D-2)*(vD-H(D))/(4*den)
                            ud=cost/(P(D)-vD)
                            ell2=(ud/D-u4/2)/(D-2);ell1=u4/2-2*ell2
                            gate=iv(0)
                            for d,coef in enumerate(pc[::-1]):
                                gate+=coef*(ell1*e**(d+2)/(d+2)+ell2*e**(d+3)/(d+3))
                            counts["gates",old]+=1
                            if gate.sign() not in (-1,1):
                                raise AssertionError(("unresolved integral",ids,ti,old,s,S,R,D,e,gate))
                            signs[old,gate.sign()]+=1
print("regular reverse half choices:",counts["reverse"])
for k in [3,6,8]:
    print("earlier placement",("6 or 7" if k==6 else "8 or 9" if k==8 else "3"),"forward clock choices:",counts["pairs",k])
for k in [3,6,8,9]:
    print("earlier placement",("6 or 7" if k==6 else str(k)),"signed nonzero primitives:",signs[k,-1],signs[k,1],"total",counts["gates",k])
print("all literal earlier placements excluded in the stated rigid two-failure chart")
