"""Strict old five-row bank with its truthful final physical primitive."""
from fractions import Fraction as F
from pathlib import Path
import sys
from math import prod
ROOT=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(ROOT/'erk12-twenty-r5-collinear-old-ingress'))
from old import dot,act,cp,nz,solve,ev,ip
from runpy import run_path
R=run_path(str(ROOT/'erk12-twenty-r5-collinear-old-ingress'/'physical.py'))['R']

def build(a,b,c,h):
    z=0*a;one=1+z
    u=b*c*h*(a-b)/(a*(3*a*c+a*h-2*c*h))
    d_a=-a*a/2
    d_b=u*a-b*b/2
    E=2*a/3+(c-a)*(((u*a*a-b**3/3)/d_b)-2*a/3)/(b-a)
    Fval=(c-a)*u*d_a/(d_b*(b-a))
    U1,U2=a*a-E*a,b*b-E*b
    V1,V2=d_a-Fval*a,d_b-Fval*b
    w=c**3/3-E*c*c/2
    k=-Fval*c*c/2
    det=U1*V2-U2*V1
    assert nz(det)
    t1,t2=(w*V2-U2*k)/det,(U1*k-w*V1)/det
    Ac=[c-t1-t2,t1,t2]
    d_c=a*t1+b*t2-c*c/2
    v=[a,b,c]
    d0=[d_a,d_b,d_c]
    nu=[1/(d_i*prod(x-y for j,y in enumerate(v)if i!=j))for i,(x,d_i) in enumerate(zip(v,d0,strict=True))]
    M=[dot(nu,[x**j for x in v])for j in range(4)]
    assert nz(M[1])
    tap=[h*h*x/(2*M[1])for x in nu]
    A=[[],[a],[b-u,u],Ac,[h-sum(tap),*tap]]
    v=[z,a,b,c,h]
    d=[z,d_a,d_b,d_c,z]
    frame=list(zip([one]*5,v,[x*x for x in v],d,cp(v,d),strict=True))
    DR=solve(frame,[[one if i==j else z for j in range(5)]for i in range(5)])[:3]
    def read(q):return act(DR,q)
    sig=[z,*[-x for x in read([x**3 for x in v])[1:]],one]
    J=read(cp(v,cp(v,d)))
    Z=read(act(A,cp(v,cp(v,d))))
    mix=read(act(A,cp(v,d)))
    return dict(A=A,D=DR,v=v,d=d,nu=nu,M=M,det=det,sigma=sig,J=J,Z=Z,mix=mix,u=u,
                interior_root=2*h*h/(3*c+h))

def rational_verify():
    a,b,c,h=F(1,5),F(2,5),F(3,5),F(1)
    f=build(a,b,c,h)
    A,D,v,d=f['A'],f['D'],f['v'],f['d']
    assert all(len(row)==i and sum(row)==v[i]for i,row in enumerate(A))
    assert [x-y*y/2 for x,y in zip(act(A,v),v,strict=True)]==d
    assert act(A,v)[-1]==h*h/2 and act(A,[x*x for x in v])[-1]==h**3/3
    assert act(A,d)[-1]==act(A,cp(v,d))[-1]==0
    assert f['M'][2]==2*h*f['M'][1]/3
    assert [ev(p,h)for p in zip(*D)]==[0,0,0,0,1]
    assert [ev(ip(p),h)for p in zip(*D)]==A[-1]+[0]
    rho=f['interior_root']
    assert rho not in v and f['sigma']==[0,h*rho,-h-rho,1]
    assert ev(f['J'],h)==ev(f['mix'],h)==0
    assert ev(f['Z'],h)==h*h/(2*f['M'][1])!=0
    assert ev(ip(f['J']),h)==ev(f['Z'],h)
    # Independent word census, with actual causal old vector profiles.
    layer=[([F(1)]*5,[F(1)])]
    words=0
    for n in range(4):
        for x,p in layer:
            d0=act(D,x)
            if n<=2:assert d0==p+[F(0)]*(3-len(p))
            else:assert [q-w for q,w in zip(p,d0+[0],strict=True)]==[p[-1]*v for v in f['sigma']]
            words+=1
        layer=[w for x,p in layer for w in ((act(A,x),ip(p)),(cp(v,x),[F(0)]+p))]
    assert words==15
    print('true rational old stages:',A)
    print('all 15 actual low words, literal I_h D_R, and actual endpoint evaluation pass')
    print('monic cubic synthetic second root',rho,'nominal-zero quartic actual J',f['J'])
    print('nonzero actual highest mixed read at h:',ev(f['Z'],h))
if __name__=='__main__':rational_verify()
