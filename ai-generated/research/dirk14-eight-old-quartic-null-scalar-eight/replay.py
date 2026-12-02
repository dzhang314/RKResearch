#!/usr/bin/env python3
"""Joint physical eighth row and scalar attach with the changed degree-four old bank."""
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
from types import ModuleType

from flint import arb as A, arb_mat as Mat, arb_poly as Poly, ctx
from sympy import Rational as Q

BASE=Path(__file__).resolve().parents[1]
def verified(name,digest):
    p=BASE/name
    sf=p/"SHA256SUMS"
    assert sha256(sf.read_bytes()).hexdigest()==digest
    for line in sf.read_text().splitlines():
        h,f=line.split(maxsplit=1)
        assert sha256((p/f).read_bytes()).hexdigest()==h
    return p

seven=verified("dirk14-eight-old-quartic-null-scalar-seven",
               "80b9030e68b8d52b00156015aa317a951dd88c891452cd2976c20e40935f12fd")
motion=verified("dirk14-null-restore-constant-eight",
                "134879f66a2538853be6b8d3ed5f47f0bd7eb6761595a69461387c370fae8665")
spec=spec_from_file_location("quartic_old_scale",seven/"replay.py")
old=module_from_spec(spec)
spec.loader.exec_module(old)
# Import only proven, moving-head definitions, not the predecessor's fixed old/late attachment.
path=motion/"replay.py"
prefix,rest=path.read_text().split("\nB3=hull(",1)
assert "\ndef moving(z):\n" in prefix and rest.startswith("[I,b(Q(2,3)),b(Q(1,3))]")
M=ModuleType("literal_moving_head")
exec(compile(prefix,str(path),"exec"),M.__dict__)
ctx.dps=210
Z,O,X,b,hull,nz,dot,sign,sep=old.Z,old.O,old.X,old.b,old.hull,old.nz,old.dot,old.sign,old.sep
J=lambda p:p.integral()
moment=old.moment

def in_bracket(t,interval):
    return b(interval[0])<t.lower() and t.upper()<b(interval[1])

def nutube(p,mid,box,radius):
    t=mid+A(0,b(radius).upper())
    assert in_bracket(t,box),(t,box)
    assert sign(p(t.lower()))*sign(p(t.upper()))==-1,(t,p)
    nz(p.derivative()(t))
    return t

class Frame:
    def __init__(self,data):
        self.data=data
        s,af,ax,bx,*_=data
        self.W=hull([Z,O,ax,bx])
        I=[moment(self.W*X**j) for j in range(10)]
        G=Mat([[I[i+j] for j in range(4)] for i in range(4)])
        nz(G.det())
        self.inv=G.inv()
        self.base=list(self.inv*Mat([[-I[i+4]] for i in range(4)]))
        self.c0,self.c1=[nz(-I[i+4]-dot(I[i:i+4],self.base)) for i in (4,5)]
        assert self.c0>0
        self.S,self.T=[list(self.inv.transpose()*Mat([[m] for m in I[j:j+4]])) for j in (4,5)]
    def scalar(self,h):
        mu=h.sm
        A0=Poly([x*y for x,y in zip(self.S,mu[:4])]+[-mu[4]])
        A1=Poly([x*y for x,y in zip(self.T,mu[:4])]+[Z,-mu[5]])
        return self.c1*A0-self.c0*A1,A0
    def attach(self,h,eta,A0):
        alpha=nz(self.c0/nz(A0(eta)))
        c=list(self.inv*Mat([[alpha*mu*eta**j] for j,mu in enumerate(h.sm[:4])]))
        L=Poly([d+e for d,e in zip(self.base,c)]+[O])
        site=[eta*y for y in h.pnodes]
        E=hull(site)
        return alpha,L,site,E
    def gate(self,h,eta,alpha,L,E,t):
        co=nz(moment(self.W*E*M.quotient_num(L,t)))
        y=t/nz(eta)
        v=nz(t*eta**3*alpha/co)
        E0,E1=v-h.p0(y),v*y-h.p1(y)
        V0,V1=v*h.V0(y)-J(h.p0)(y),v*h.V1(y)-J(h.p1)(y)
        return V0*E1-V1*E0,V0,E0,v,y

ET=(".548",".550")
FT=((".071",".082"),(".235",".255"),(".480",".489"),(".75",".78"))
ZT=("2.691","2.693")

def certify():
    f=Frame(old.old_scale())
    def point(q):
        h=M.moving(b(q))
        eq,A0=f.scalar(h)
        eta=old.root(eq,*ET,68)
        alpha,L,site,E=f.attach(h,eta,A0)
        v=old.root(L,*FT[2],51)
        return eta,v,f.gate(h,eta,alpha,L,E,v)[0]
    lo,hi=map(Q,ZT)
    assert sign(point(lo)[2])==-1 and sign(point(hi)[2])==1
    for _ in range(100):
        q=(lo+hi)/2
        k=sign(point(q)[2])
        assert k
        if k<0:lo=q
        else:hi=q
    ep=point(lo),point(hi)
    assert sign(ep[0][2])==-1 and sign(ep[1][2])==1
    z=b(lo).union(b(hi))
    h,hm=M.moving(z),M.moving(b((lo+hi)/2))
    eq,A0=f.scalar(h)
    eqm,A0m=f.scalar(hm)
    em=old.root(eqm,*ET,68)
    eta=nutube(eq,em,ET,"1e-17")
    assert eta>0
    alpha,L,site,E=f.attach(h,eta,A0)
    am,Lm,sm,Em=f.attach(hm,em,A0m)
    fill=[nutube(L,old.root(Lm,*I,48),I,"1e-12") for I in FT]
    assert all(0<t<1 for t in fill)
    for e,t,_ in ep:
        assert eta.lower()<e.lower() and e.upper()<eta.upper()
        assert fill[2].lower()<t.lower() and t.upper()<fill[2].upper()
    s,af,ax,bx,K,zold,c,Dec,sigma,F=f.data
    xs=[Z,*site,*fill,ax,bx,O]
    assert len(xs)==13
    sep(xs)
    print("Outer sign change and five nested simple roots with fixed uniform separated branch tubes.")
    P=f.W*E*L
    assert 0 in moment(P)
    assert all(0 in moment(f.W*L*X**j)-alpha*eta**j*h.sm[j] for j in range(6))
    ns=[]
    bw=[]
    for i,t in enumerate(xs):
        Qi=hull(xs[:i]+xs[i+1:])
        a=nz(moment(Qi))
        ns.append(a)
        bw.append(nz(a/nz(Qi(t))))
    assert all(0 in dot(bw,[x**j for x in xs])-O/(j+1) for j in range(14))
    U=nz(eta**3*alpha)
    hh=[Z]+[nz(xs[i]*U/ns[i]) for i in range(1,11)]
    assert all(0 in t-v for t,v in zip(hh[1:6],h.ph))
    B2=hull([O,bx])
    assert all(0 in dot([a*v for a,v in zip(bw[:11],hh)],
                        [B2(t)*t**j for t in xs[:11]]) for j in range(9))
    nz(bw[1]/2)
    assert len([bw[1]/2,*bw])==14
    print("Thirteen distinct scalar sites through degree thirteen, fourteen live physical shares, exact constant cofactor.")
    D8,V0,E0,v,y=f.gate(h,eta,alpha,L,E,fill[2])
    assert 0 in D8
    assert 0 in (v-hh[8])    # scalar site index 8 is filler three
    d=nz(V0/nz(E0))
    V=[y**j for j in range(6)]+[Z,v,y*v]
    tgt=h.target(y,Z,v)
    tap=M.solve(h.feat[:7],[w-d*p for w,p in zip(tgt[:7],V[:7])])+[d]
    assert len(tap)==8
    assert all(0 in dot(tap,list(a)+[p])-w for a,p,w in zip(h.feat,V,tgt))
    print("All 72 original low reads on eight physical reverse rows, including both actual eighth marks.")
    # No shared entries with the paid reverse rows: the new forward
    # rows use reverse slots 12 and 11; filler four is unused above.
    xnext=fill[3]
    cnext=(1-xnext)/s
    assert cnext<0
    sep([*map(lambda x:old.real(K.to_sympy(x)),list(set(c))),af,cnext])
    ev=lambda p,x:sum((old.real(K.to_sympy(u))*x**j for (j,),u in p.items()),Z)
    assert 0 in ev(sigma,af) and 0 in ev(F,af)
    rho=nz(ev(F,cnext)/nz(ev(sigma,cnext)))
    D0=[[old.real(K.to_sympy(q)) for q in row] for row in Dec]
    for x,row in ((af,[b("1/10")]),(cnext,[b("1/7"),rho])):
        rem=[x**(j+1)/(j+1)-dot(row,[t**j for t in (af,cnext)]) for j in range(5)]
        phys=[s*dot(rem,col) for col in zip(*D0)]+[s*u for u in row]
        assert all(q.is_finite() for q in phys)
        assert 0 in sum(phys,Z)-s*x
        assert 0 in dot(row,[ev(sigma,t) for t in (af,cnext)])-ev(F,x)
    print("Both independently available physical forward restore rows rebuilt; first is reverse-last and next uses unused filler four.")
    err=nz(-15*moment(X*P))
    print("Order-fifteen scalar bush strict sign:",sign(err))
    return f,h,z,eta,alpha,fill,site,xs,bw,hh,tap,y,v,err

if __name__=="__main__":
    f,h,z,eta,alpha,fill,site,xs,bw,hh,tap,y,v,err=certify()
    print("Outer z:",z.str(16),"; scale:",eta.str(13),"; fillers:",*(t.str(11) for t in fill))
