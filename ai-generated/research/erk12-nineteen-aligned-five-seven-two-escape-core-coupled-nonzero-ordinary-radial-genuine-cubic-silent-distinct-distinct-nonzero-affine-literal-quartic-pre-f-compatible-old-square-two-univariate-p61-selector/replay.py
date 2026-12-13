#!/usr/bin/env python3
"""Held two-univariate F61 gcd on the genuine pre-F old-square singularity."""
from hashlib import sha256
from pathlib import Path
import resource

resource.setrlimit(resource.RLIMIT_CPU,(2,3))
resource.setrlimit(resource.RLIMIT_AS,(128 << 20,128 << 20))
PARENT="erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-nonzero-affine-literal-quartic-reciprocal-integrality-p61"
HELPER="0901c3fd2f051ee26b1f40082d33c893b114ceb120506a6b1e54b1e199aa6113"

class Open(Exception):
    pass

def need(ok,label):
    if not ok:
        raise Open(label)

def helpers():
    path=Path(__file__).resolve().parent.parent/PARENT/"replay.py"
    with path.open("rb") as f:
        b=f.read(32769)
    assert len(b)<=32768 and sha256(b).hexdigest()==HELPER
    src=b.decode("utf-8")
    begin,end="\np = 61\n","\ndef det("
    assert src.count(begin)==src.count(end)==1
    block=src.split(begin,1)[1].split(end,1)[0]
    env={}
    exec(compile("p = 61\n"+block,"pinned polynomial helpers only","exec"),env)
    assert env["p"]==61
    return env["P"],env["iv"],env["d5"]

def degree(f):
    return len(f.a)-1

def monic(f):
    return f/f.a[-1] if f.a else f

def wire(f):
    return bytes(f.a).hex() if f.a else "-"

def euclid(a,b):
    a,b=monic(a),monic(b)
    steps=[]
    for _ in range(10):
        if b==0:
            return a,steps
        q,r=a.qrem(b)
        assert q*b+r==a and degree(r)<degree(b)
        steps.append((degree(a),degree(b),degree(r)))
        a,b=b,monic(r)
    raise AssertionError("bounded Euclidean descent did not finish")

def check():
    P,iv,d5=helpers()
    p,t=61,7
    x=2*t-1
    A=d5(2*t)%p
    b1=(3-40*t)%p
    b2=(-2*(4752*t**5-5280*t**4+1800*t**3-240*t*t+1))%p
    b3=(-528*t**5)%p
    w=(2+2*b1+4*b2+8*b3)%p
    need(d5(t)%p==0 and (33*x**4-30*x*x+5)%p==0 and
         (264*x**3-120*x)%p==46,"fixed simple quartic place")
    need((A,b1,b2,b3,w)==(42,28,45,1,2),"literal harmonic coefficients")
    r=P((0,1))
    z=2-r
    fr=r*r*z
    h=2+b1*r+(b2+2*b3)*r*r
    jh=-2*r*z
    qh=w*r*r
    gh=h+qh-jh/4
    Mh=qh+2*gh
    Z0h=h*5/2+2*qh-jh/2
    mu=(3+4*b3*iv(A))%p
    kt=(8+mu)*A*iv(4)%p
    N=(-2*(b1+2+(b2+2*b3-iv(2))*r-(w+2*kt)*z))/w
    Z=(gh-z*N)/2
    C=N*4/A
    D=(h-Z)*4/A-mu*fr
    A0=Mh*(2*z+w*r)-4*w*r*(Z-Z0h)
    # The exact original zeta coefficient equation, cleared before evaluating r.
    assert -2*w*r*r*Z==4*z*kt*fr-4*z*h-gh*(w*r*r-2*z*z)
    assert (C.a,D.a,Mh.a,A0.a)==((39,40),(42,0,21,6),(4,58,38),(16,2,16,5))
    F=r*C*A0-8*Mh*D
    assert degree(F)<=5
    need(degree(F)==5 and F[5]==23,"true degree-five projective leader")
    need(degree(C)==1 and C(28)==0 and
         (F(0),F(2),F(28))==(59,52,53),"guard on r,z,C before recovering s")
    assert r*z*C*A0-8*z*Mh*D==z*F

    K=2*Mh*gh+w*r*(Mh+4*Z0h)*N
    G=(2*D-r*C*(w*r+z/2))*K+2*w*w*r*r*N*(r*C*(h-Z)+2*r*D)
    # Independent literal elimination check from the linear compatibility coefficients.
    C0=-(w*r+z/2)*K+2*w*w*r*r*N*(h-Z)
    C1=2*z*K+4*w*w*r*r*r*z*N
    assert r*z*C*C0+D*C1==z*G and degree(G)<=7
    common,steps=euclid(F,G)
    assert common!=0
    for f in (F,G):
        q,r0=f.qrem(common)
        assert r0==0 and q*common==f
    print("p61 F5",wire(F),"G cap7",wire(G),"checked Euclid",steps,flush=True)
    print("guards F(0),F(2),F(28)",F(0),F(2),F(28),"common",wire(common),flush=True)
    print("EMPTY paid Phi-nonzero compatible old square" if degree(common)==0
          else "OPEN positive necessary r support",flush=True)

def main():
    try:
        check()
    except Open as e:
        print("OPEN",str(e),flush=True)

if __name__=="__main__":
    main()
