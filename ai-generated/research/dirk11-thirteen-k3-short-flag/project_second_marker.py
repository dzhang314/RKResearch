"""Project the two-root divided difference of the independent second ghost marker."""
from pathlib import Path
import json
from hashlib import sha256

root=Path(__file__).resolve().parent
src=root.parent / "dirk11-thirteen-weighted-first-two-ghost-degree360/project.py"
# Everything up through the generic Sylvester resultant and the shared compact
# complementary minors is common to the published first two-root projection.
assert sha256(src.read_bytes()).hexdigest() == "95050adfc1f07b8c47fe59e13aa4388bc5b774e85b74ca2092cd62b09d0efead"
s=src.read_text()
exec(compile(s[:s.index("v=coeffresultant([c0,c1,c2,c3],phi,3,2,F)")],str(src),"exec"))

# A rank-four quotient element represented by the unreduced source for M_r.
# I^k X^m = X^(m+k)/(m+1)...(m+k)
from math import prod as product
def primitive_pi(k):
    return sum(C(co)*u**(j+k)/product(range(j+1,j+k+1))
               for j,co in enumerate([F(0),p*p,p*D,D]) if co!=0)
i2=primitive_pi(2); i3=primitive_pi(3)
m0=C(bm)*((u-1)*i2-2*i3)+C(Hb)*i3
m1=C(bl)*((u-1)*i2-2*i3)-C(Hb)*i3
def wedge(y):
    out={}
    for i,j in pairs:
        j0,j1=[ii for ii in range(4) if ii not in (i,j)]
        v=F(0)
        for k,l in pairs:
            r0,r1=[ii for ii in range(4) if ii not in (k,l)]
            b1=pp[r0][j0]*pp[r1][j1]-pp[r0][j1]*pp[r1][j0]
            b2=(pp[r0][j0]-pp[r0][j1])*hs[r1]+hs[r0]*(pp[r1][j1]-pp[r1][j0])
            v+=(-1)**(i+j+k+l)*(hc4.v[k]*y.v[l]-hc4.v[l]*y.v[k])*(b*b1+D*p**3*b2)
        out[i,j]=v
    return out
def divided(y):
    w=wedge(y)
    co=[w[0,1],-w[0,2],w[0,3],w[1,2]-w[0,3],-w[1,3],w[2,3]]
    return [sum(x[i]*w for x,w in zip(mon,co)) for i in range(3)]
lo=divided(m0);hi=divided(m1)
psim=[lo[0],lo[1]+hi[0],lo[2]+hi[1],hi[2]]
tick(('second marker divided difference',dims(Ext([F(0)]*4,F)(psim))))
v=coeffresultant([c0,c1,c2,c3],psim,3,3,F)
tick(('relative marked resultant',dims(v)))
sa=norm(v,1)
tick(('intermediate',dims(sa)))
na=norm(sa,1)
tick(('absolute',dims(na)))
dc=list(map(int,json.loads((src.parent.parent/'dirk11-thirteen-k3-unramified-9049/d360.json').read_text())))
D360=pol(dc)
if args.sample is None:
    assert args.exact and na.n.degree()==2396
    assert not (na.n % D360), "D360 did not divide absolute marked resultant"
    assert na.n and (D360.gcd(JAC*ZX)).degree()==0
    print('nonzero marked resultant numerator exactly divisible by D360',flush=True)
else:
    assert (args.prime,args.sample)==(109,43) and not na.n
    print("sample 109, z=43: marked absolute resultant vanishes")

if args.sample is not None and args.prime is not None:
    prime=args.prime
    def atom(u):
        return int(u.n[0])*pow(args.sample,-u.k,prime)*pow(int(JAC(args.sample)),-u.j,prime)%prime
    def evA(U,a):
        return sum(atom(vv)*pow(a,i,prime) for i,vv in enumerate(U.v))%prime
    def evAP(U,a,p):
        return sum(evA(vv,a)*pow(p,i,prime) for i,vv in enumerate(U.v))%prime
    def uniqueline(F,G):
        h=F.gcd(G)
        print('gcd', h, flush=True)
        assert h.degree()==1
        assert F.derivative().gcd(h).degree()==0, "triangular root must be simple"
        return -int(h[0])*pow(int(h[1]),-1,prime)%prime
    Aout=uniqueline(nmod_poly([atom(xi) for xi in hc],prime),nmod_poly([atom(xi) for xi in sa.v],prime))
    Pout=uniqueline(nmod_poly([evA(xi,Aout) for xi in [-9*s0,(6*s1-9*s0)/2,(s1-3*s2-s0)/2,E(1)]],prime),nmod_poly([evA(xi,Aout) for xi in v.v],prime))
    first=nmod_poly([evAP(vv,Aout,Pout) for vv in [c0,c1,c2,c3]],prime)
    sec=nmod_poly([evAP(vv,Aout,Pout) for vv in psim],prime)
    Rtrue=nmod_poly([evAP(vv,Aout,Pout) for vv in phi],prime)
    Rout=uniqueline(first,sec)
    assert (Aout,Pout,Rout)==(96,61,54) and uniqueline(first,Rtrue)==Rout
    assert first.degree()==3 and sec.degree()==3
    assert not D360(43) and D360.derivative()(43)
    print('Both wedges give the same (a,p,r)=(96,61,54); all triangular roots simple.')
