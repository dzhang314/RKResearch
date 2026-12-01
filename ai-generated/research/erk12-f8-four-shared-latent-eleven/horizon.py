"""Exact continuous degree-eleven compatibility and a guarded forward-horizon root."""
import os,sys
from pathlib import Path
from hashlib import sha256
source=Path(os.getenv('RK_SEVEN_OLD_PACKET',
    str(Path(__file__).resolve().parent.parent/'erk12-f8-four-shared-latent-ten')))
assert sha256((source/'ingress.py').read_bytes()).hexdigest()=='1b17300b647316da6ea9c4f7ab630c978ff4a3b79588af58287dfac3f74cd360'
sys.path.insert(0,str(source))
from ingress import *
from sympy import Poly
from sys import argv
def gate():
    L,D,W,V,mu,mp,mt,kr,zp,zt,w,y,li=ingress()
    sigs=[]
    for f in V.values():
        if arank(sigs+[f])>len(sigs):sigs.append(f)
    assert len(sigs)==3
    jj=(3,4)
    reads=[[E(f,y[j])-zp[j]*E(f,y[0])-zt[j]*E(f,y[1])for f in sigs]for j in jj]
    vv0=reads[0];vv1=reads[1]
    cs=[vv0[1]*vv1[2]-vv0[2]*vv1[1],vv0[2]*vv1[0]-vv0[0]*vv1[2],vv0[0]*vv1[1]-vv0[1]*vv1[0]]
    assert any(cs)
    s0=[AZ]*5
    for a,f in zip(cs,sigs):s0=plus(s0,f,a)
    for j in jj:assert E(s0,y[j])-zp[j]*E(s0,y[0])-zt[j]*E(s0,y[1])==AZ
    Bi=J(s0)
    # Primitive in primal X, I_{1-X} sigma.
    co=[AZ]*len(Bi)
    for j,value in enumerate(Bi):
        u=nod([AO]*j)
        if j%2:u=[-v for v in u]
        co=plus(co,u,value)
    hn=nod([AZ,AO,1-y[-2],1-y[-1]])
    A=E(J(mul(hn,co)),AO)
    B=E(J(mul([AZ]+hn,co)),AO)
    assert A!=AZ and B!=AZ
    h0=mul(hn,[B,-A])
    assert E(J(mul(h0,co)),AO)==AZ
    # H(theta) is characterized by the two true endpoint contact values.
    T=sy.Symbol('T')
    base=lambda vals:Poly.from_dict({(i,):v for i,v in enumerate(vals) if v!=AZ},T,domain=K)
    z=base([AZ,AO]);a=12*z*z-45*z+40;b=15*(z-2)**2
    Vn=z*a
    N=16*z*z*sum((K.to_sympy(h0[i])*a**i*b**(5-i)for i in range(6)),base([]))
    N-=a**3*(3*Vn**2-15*Vn*b+20*b*b)*sum((K.to_sympy(h0[i]*2**i)*z**(5-i)for i in range(6)),base([]))
    assert N
    # Remove only explicit guarded factors.
    for f in (z,z-2,a,Vn-2*b):
        while N.rem(f).is_zero:N=N.exquo(f)
    N=N.monic()
    p0=Poly(0,T,domain=sy.QQ);p1=p0
    for i in range(N.degree()+1):
        u=N.nth(i)
        up=K.from_sympy(u).to_list()
        if not up:continue
        p0+=Poly(sy.Rational(Q(str(up[-1])))*T**i,T,domain=sy.QQ)
        if len(up)==2:p1+=Poly(sy.Rational(Q(str(up[0])))*T**i,T,domain=sy.QQ)
    norm=(p0*p0-Gm.discriminant()*p1*p1).clear_denoms()[1].primitive()[1]
    print('genuine one exact degree-eleven compatibility; guarded theta polynomial degrees',N.degree(),norm.degree(),flush=True)
    return N,norm, h0, s0

def sign(x):
    u=K.from_sympy(x).to_list()
    if not u:return 0
    if len(u)==1:return 1 if u[0]>0 else -1
    b,a=[Q(str(v)) for v in u]
    if not a:return 1 if b>0 else -1
    if a*b>0:return 1 if a>0 else -1
    D=Q(Gm.discriminant());v=a*a-D*b*b
    return (1 if a>0 else -1) if v>0 else (1 if b>0 else -1)

if __name__=='__main__':
    p,P,h,v=gate()
    ints=P.intervals(eps=sy.Rational(1,10**8))
    print('norm real root count',len(ints))
    good=[]
    for (a,b),m in ints:
        if a!=b and sign(p.eval(a))*sign(p.eval(b))<0:
            good.append((a,b))
            print('guarded polynomial root approx',float((a+b)/2),'exact enclosing interval',a,b,flush=True)
    print('norm factors',[(f.degree(),e)for f,e in P.factor_list()[1]],flush=True)
