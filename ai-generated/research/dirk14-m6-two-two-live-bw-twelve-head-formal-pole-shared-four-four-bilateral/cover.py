"""Prospective fifth and sixth sextics from the separately calibrated fourth marks."""
from fractions import Fraction as F
from hashlib import sha256
from math import isqrt
from pathlib import Path
import contextlib,io,os,runpy,sys
here=Path(__file__).resolve().parent
name="dirk14-m6-two-two-live-bw-twelve-head-formal-pole-fourth-amplitude-corrected"

def load(mode):
    T=dict(line.split("\t") for line in (here/"PINNED.tsv").read_text().splitlines()[1:])
    roots=os.environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(os.pathsep)
    folder=next(Path(r)/name for r in roots if (Path(r)/name/"SHA256SUMS").is_file()
        and sha256((Path(r)/name/"SHA256SUMS").read_bytes()).hexdigest()==T[name])
    orig=sys.argv[:]
    sys.path.insert(0,str(folder)); sys.argv=[str(folder/"gate.py"),mode]
    try:
        with contextlib.redirect_stdout(io.StringIO()):
            return runpy.run_path(str(folder/"gate.py"))
    finally:
        sys.argv=orig
        sys.path.pop(0)

def types(G,mode):
    global val,nz,one,zero,lower_abs
    val,nz=G["val"],G["nz"]
    zero,one=val(0),val(1)
    if mode=="direct":
        from rational_intervals import I
        P=1<<512
        def sqr(z):
            assert z.a>0
            def il(v):
                n=isqrt((v.numerator*P*P)//v.denominator)
                assert F(n*n,P*P)<=v<F((n+1)**2,P*P)
                return n
            return I(F(il(z.a),P),F(il(z.b)+1,P))
        def amin(z):return z.absmin()
    else:
        def sqr(z):
            assert z>0
            return z.sqrt()
        def amin(z):return z.abs_lower()
    lower_abs=amin
    return sqr,amin

class P:
    def __init__(self,c):
        self.c=list(c) if isinstance(c,(list,tuple)) else [c]
    def __add__(self,s):
        s=s if isinstance(s,P) else P(s)
        a,b=self.c,s.c;k=max(len(a),len(b))
        return P([(a[i] if i<len(a) else zero)+(b[i] if i<len(b) else zero) for i in range(k)])
    __radd__=__add__
    def __neg__(self):
        return P([-a for a in self.c])
    def __sub__(self,s):
        return self+(-s)
    def __rsub__(self,s):
        return (-self)+s
    def __mul__(self,s):
        if not isinstance(s,P):return P([a*s for a in self.c])
        a,b=self.c,s.c;k=len(a)+len(b)-1
        out=[zero]*k
        for i,u in enumerate(a):
            for j,v in enumerate(b):
                out[i+j]=out[i+j]+u*v
        return P(out)
    __rmul__=__mul__
    def __truediv__(self,s):
        assert nz(s)
        return self*(one/s)
    def __pow__(self,n):
        out=P(one)
        for _ in range(n):out=out*self
        return out
    def __call__(self,z):
        out=zero
        for a in self.c[::-1]:out=out*z+a
        return out
    def integral(self):
        return P([zero]+[v/(i+1) for i,v in enumerate(self.c)])
    def root_quot(self,roots):
        # The exact simple factors are paid by the stage argument. Traverse
        # away from the smaller of 1 and |root| to avoid interval amplification.
        z=self.c
        for r in roots:
            n=len(z)-1
            assert n>0
            g=[zero]*n
            if lower_abs(r)>1:
                g[0]=-z[0]/r
                for i in range(1,n):
                    g[i]=(g[i-1]-z[i])/r
                assert not nz(g[-1]-z[-1])
            else:
                g[-1]=z[-1]
                for i in range(n-2,-1,-1):
                    g[i]=z[i+1]+r*g[i+1]
                assert not nz(z[0]+r*g[0])
            z=g
        return P(z)

def reduced(p,ip,Z,s,L,H,W,IW,E,Psi,roots):
    # In the true polynomial each bracket separately vanishes at the
    # already genuine exterior heads. First divide those smaller factors
    # and only then multiply; this avoids two powers of interval loss.
    A=(L*IW+E*H).root_quot(roots)
    J=(L*ip+Psi*H).root_quot(roots)
    C=(H-L*W).root_quot(roots)
    return Z*(Z-s)*L*A+J*C

def lagrange(nodes,values):
    Z=P([zero,one]);p=P(zero)
    for i,(z,c) in enumerate(zip(nodes,values,strict=True)):
        t=P(c)
        for j,w in enumerate(nodes):
            if i!=j:t=t*((Z-w)/(z-w))
        p=p+t
    return p

def i3(z,x):return z**4/4-(1+x)*z**3/3+x*z*z/2

def early(G,mode):
    sqr,_=types(G,mode)
    at,center,D,scales,sign=map(G.__getitem__,('at','center','D','scales','sign'))
    Z=P([zero,one]);groups=[]
    for group in G["groups"]:
        a=center(group["a"],G["ra"]); rec=[]
        fi=[at(D["D"][i+1:],a) for i in range(6)]
        for ix,box in enumerate(group["boxes"]):
            ex,ei=box["x"]
            if F(ei):continue
            x=center(ex,G["rx"])
            F2=scales(D,a,x,at,D["b2"],D["c2"],zero)
            ts=[center(c,G["rt"]) for c,v in box["t"] if not F(v)]
            ts=[t for t in ts if not nz(at(F2,t))]
            assert len(ts)==1
            t=ts[0]; q=x*x-4*x+1
            assert all(nz(z) for z in (t,q,2*x-1,x-2,t-a,at(fi,t)))
            s=a/t; y=-x*(x+1)/q
            p3=Z*(Z-1)*(Z-x);p4=p3*(Z-y);p5=p4*(Z-s);Ip5=p5.integral()
            V=(Z**2*(P(3*x)-Z*(1+x))+p3*(3*y))/(2*x-1)
            IV=V.integral()
            I4=p4.integral()
            ep=((Z*(6*(1-x)**2)-x*(1+x))/(5*(1-2*x)*(2-x))-y)*((1-2*x)/12)
            E=-(Z*(2*q)+x*(x+1))/(4*(x-2)*(2*x-1))-y/4
            roots=(one,x,y); Sr=(one,x**3*(x-2)/(1-2*x),i3(y,x)/i3(one,x))
            c0=p4(s)*IV(s)-I4(s)*V(s); c1=I4(s)-ep(s)*V(s)+p4(s)*E(s)
            dis=c1*c1-4*ep(s)*c0;sv=sign(dis)
            assert sv in (-1,1)
            if sv<0:continue
            psi=lagrange(roots,[-Ip5(z)/r for z,r in zip(roots,Sr,strict=True)])
            assert nz(psi(zero)) and nz(Ip5(s)) and nz(ep(s)) and nz(p4(s))
            L=Z*t-a; H=P([f*t**i for i,f in enumerate(fi)])*((t-a)/at(fi,t))
            for sign_r in (-1,1):
                r=(-c1+sign_r*sqr(dis))/(2*ep(s))
                al=(r-V(s))/p4(s)
                W=V+p4*al;IW=IV+I4*al; J=E+ep*al
                Q5=reduced(p5,Ip5,Z,s,L,H,W,IW,J,psi,roots)
                assert len(Q5.c)==7 and nz(Q5.c[6])
                rec.append(dict(ix=ix,sign=sign_r,a=a,x=x,y=y,s=s,t=t,r=r,Z=Z,roots=roots,Sr=Sr,
                    p5=p5,Ip5=Ip5,W=W,IW=IW,J=J,psi=psi,L=L,H=H,Q5=Q5))
        groups.append((a,rec))
    assert [len(r) for _,r in groups]==[32,16,24,16,20,24]
    return groups

def next_exterior(b,u):
    roots=b["roots"];x=b["x"];y=b["y"];s=b["s"];Z=b["Z"]
    p5=b["p5"];L=b["L"];H=b["H"];W=b["W"]
    assert all(nz(u-v) for v in (zero,*roots,s))
    assert nz(L(u)) and nz(p5(u)) and nz(H(u))
    h=H(u)/L(u)
    p6=p5*(Z-u);Ip6=p6.integral()
    old=(*roots,u);rs=(*b["Sr"],h)
    Psi=lagrange(old,[-Ip6(z)/r for z,r in zip(old,rs,strict=True)])
    assert nz(Psi(zero))
    al5=(h-W(u))/p5(u)
    W5=W+p5*al5; IW5=b["IW"]+b["Ip5"]*al5
    J5=b["J"]+b["psi"]*al5
    Q6=reduced(p6,Ip6,Z,s,L,H,W5,IW5,J5,Psi,old)
    assert len(Q6.c)==7 and nz(Q6.c[6])
    return Q6

def reflect_heads(b,u,reflected):
    T=(b["t"],b["t"]*b["x"],b["t"]*b["y"],b["t"]*u)
    return tuple(one-v for v in T) if reflected else T
