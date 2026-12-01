"""Actual separated and co-site seventh tests in both rank-four polar embeddings."""
from pathlib import Path
from runpy import run_path
from sympy import QQ,sqrt
from sympy.polys.fields import field
from sympy.polys.rings import ring

p=Path(__file__).resolve().parent.parent/"dirk14-degree-seven-one-height-polar-quiet-six"/"replay.py"
m=run_path(str(p))
K=QQ.algebraic_field(sqrt(5))
for sg in (1,-1):
    k=K.from_sympy((3+sg*sqrt(5))/2)
    F,r=field("r",K)

    Z,O=F.zero,F.one
    d=m["fixture"](F,K,r,k)
    z,v=d["X"][3:5]
    P,t,J,ev,ip=[d[q]for q in ("P","t","J","ev","ip")]
    G,B,H,T4,T5,R0,R1=[d[q]for q in ("G","B","H","T4","T5","R0","R1")]
    Yr,y=ring("y",F)
    def can(s):
        if not s: return Z
        c=s.denom.LC
        return s.raw_new(s.numer.mul_ground(K.one/c),s.denom.mul_ground(K.one/c))
    def Y(p):
        return Yr.from_dict({i:can(vv) for i,vv in p.items()})
    def e(p,u):
        return sum((can(a)*(u**j if j else Yr.one)for (j,),a in p.items()),Yr.zero)
    def ix(p):
        return sum(can(a)/(j+1)*y**(j+1)for (j,),a in p.items())
    def act(p):
        return can(B*p.get((3,),Z))+can(p.get((4,),Z))*Y(T4)+can(p.get((5,),Z))*Y(T5)
    B4=t*(t-r)*(t-z)*(t-v)
    C5=(t-1)*B4
    ell0=can((1-r)*(1-z)*(1-v))*(1-y)
    l=ell0-H*(act(t*B4)-y*act(B4))
    n=-H*(ix(t*B4)-y*ix(B4))
    Ls=ip([Z,O,r,z],[Z,Z,G[2],G[3]])
    P0=(t-v)*Ls
    A=(y-v)*act(C5)
    Box=Y(C5)*(act(P0)-Y(R1)+v*Y(R0))+(y-v)*(ix(C5)-Y(Ls)*act(C5))
    C=Y(C5)*ix(P0)-(y-v)*Y(Ls)*ix(C5)

    res=A*n*n-Box*n*l+C*l*l
    s=F(K.from_sympy(sg*sqrt(5)))
    alpha=1/F(k)
    beta=F(2)/(5+s)
    assert not (l-2*(2+s)*r*(r-1)*(y-v)*(y-v/2)/5)
    assert not (n-y**3*(y-v)**3/180)
    assert not (res-(2+s)*r*(1-r)*y**4*(y-1)*(y-r)**2*(y-z)**2*(y-v)**6/360)
    assert s*s-5==Z and 2+s!=Z
    print("Embedding %+d: original polynomial-cleared separated seventh resultant has only actual chronological collision factors."%sg)

    phi=B4/ev(B4,O)
    def hd(p):
        return p.get((2,),Z)+3*O/2*p.get((3,),Z)+9*O/5*p.get((4,),Z)+2*p.get((5,),Z)
    def ga(p,u):
        return B*p.get((3,),Z)+ev(T4,u)*p.get((4,),Z)+p.get((5,),Z)*ev(T5,u)
    f0=hd(C5)
    f1=ga(C5,O)
    s0=hd(phi)
    s1=ga(phi,O)
    assert J(P0,O)+H*hd(P0)==Z
    lo=Yr.one-H*act(phi)
    assert not (lo+3*s*r*(y-v)/(25*(r-alpha)*(r-beta)))
    assert 1-H*s1-3*(1+s)*r/(10*(r-alpha))==Z
    assert f0+(5+2*s)*(r-beta)**3==Z
    A=(1-v)*(1-H*s1)
    Bq=ga(P0,O)+(1-v)*(O/2-H*s0)-ev(R1,O)+v*ev(R0,O)
    C=hd(P0)
    rea=A*f0*f0-Bq*f0*f1+C*f1*f1
    assert rea+(9225*s+20625)*r*(r-alpha)*(r-1)**2*(r-beta)**5/10==Z
    assert 9225*s+20625!=Z and 1+s!=Z and 5+2*s!=Z
    print("Embedding %+d: all same-clock seventh cases fail the actual height-contact factor or literal feature rank."%sg)
