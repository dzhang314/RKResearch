"""Bind cofactor and Vandermonde calculations to the exact original h controls."""
from pathlib import Path
import sys
import importlib.util
HERE=Path(__file__).resolve().parent
P=HERE.parent/'dirk14-seven-old-separated-zero-pair-moving-radius'
sys.path.insert(0,str(P))
from radius_raw import build,o,S,ring
from moving_scalar import geometry
from cofactor import calculation
spec=importlib.util.spec_from_file_location('physical_moved',P/'replay.py')
l=importlib.util.module_from_spec(spec);spec.loader.exec_module(l)
physical=l.physical

def dd(k,p,x):
    return k.val([i*a for i,a in enumerate(p)if i],x)

def moments(T,N,r):
    G=T.G;Z=G.Z;O=G.O
    a=G.K.from_sympy(S.Rational(r)**2)
    delta,u=G.u(G.delta),G.u(G.Uloc)
    rt=G.K.unit
    assert rt*rt==delta
    C=calculation(a,delta,u,Z,O,lambda z:rt,bool)
    k=C['k'];t=C['p'];r=C['r']
    UU=[2*y-O for y in T.xx]
    h=T.atr(N,T.d)
    scalar_ua=[G.ev(G.B*G.X**6,x)for x in T.cl]
    q0=C['q']
    for j,(q,psi,Q) in enumerate(zip((q0,[Z]+q0),C['psi'],C['qs'])):
        inp=[Z,Z]+[k.val(q,x)for x in UU[2:]]
        act=T.act(N,inp)
        assert act[:5]==[Z]*5 and act[-1]==Z
        assert not G.dot(h,inp) and not G.dot(h,act)
        for l in range(7):
            Xpow=[x**l if l else O for x in T.xx]
            wat=[w*v for w,v in zip(T.w,act)]
            rhs=G.dot([w*x**(l+1)/(l+1)for w,x in zip(T.w,T.xx)],inp)
            assert G.dot(wat,Xpow)==rhs
            guess=G.dot(wat,[x**l if l else O for x in UU])
            assert guess==k.mom([Z]*l+Q)
        for i in range(5,12):
            x=UU[i]
            assert T.w[i]*act[i]==k.val(psi,x)/dd(k,t,x)
    w=C['denominator']
    num=C['numerator']
    assert w and num/w==256*G.dot(h,scalar_ua)
    v=C['compat']
    hy,hz=C['ycontact'],C['zcontact']
    V=k.mul(t,k.mul([-u,O],[-a,Z,O]))
    assert [(UU[i]**2-O)*dd(k,V,UU[i])*h[i]for i in [11,10]]==[hy,hz]
    print("True seven-output Vandermonde moments, contacts and h·Bc⁶ cofactor checked exactly.",flush=True)
    return C,UU,V,scalar_ua
