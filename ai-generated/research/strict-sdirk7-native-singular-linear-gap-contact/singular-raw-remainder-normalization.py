#!/usr/bin/env python3
"""Bind the raw native pseudo-step normalization to old exact degree-30 arrays."""
from pathlib import Path
from importlib.util import module_from_spec,spec_from_file_location
import sys

base=Path(sys.argv[1])
path=base/'strict-sdirk7-eight-real-singular-ghosts'/'check-singular.py'
spec=spec_from_file_location('sg_norm',path);J=module_from_spec(spec);sys.modules[spec.name]=J
spec.loader.exec_module(J)
s=J.s;z,u,v=J.z,J.u,J.v

def raw(front):
    H,B=J.profile(front,u),J.profile('A',v)
    F,G=J.adv(H),J.adv(B)
    T,L,M=J.cross(H,G),J.cross(H,G,1),J.cross(F,B,1)
    S0,S1,S2=[J.cross(H,B,i) for i in range(3)]
    return 5040*36*4*J.cross(F,G),5040**3*36*4**3*s.expand(S2*T*T-(L+M)*S1*T+L*M*S0)

for front,prime in [('Z',23),('A',31)]:
    rawQ,rawP=raw(front)
    factors=[]
    for r,o in zip((rawQ,rawP),J.ca(front,'A')):
        frac=s.cancel(r/o)
        poly=s.Poly(frac,z,domain=s.QQ)
        assert len(poly.terms())==1
        (degree,),scale=poly.terms()[0]
        assert scale.q==1 and int(scale)%prime!=0
        factors.append((degree,int(scale)))
    R=J.K.poly_ring(z)
    L=lambda p:s.Poly(p.subs(u,J.U),v,domain=R)
    q,p=(L(f) for f in J.ca(front,'A'))
    Q,P=L(rawQ),L(rawP)
    assert (q.degree(),p.degree(),Q.degree(),P.degree())==(3,9,3,9)
    m,c=factors[0]
    n,d=factors[1]
    B=q.prem(p.prem(q))
    def fixed(A,B,n,m):
        l=B.rep.to_dict()[(m,)]
        for i in range(n,m-1,-1):
            A0=A.rep.to_dict()
            c=A0.get((i,),R.zero)
            shifted={(j+i-m,): -c*w for (j,),w in B.rep.to_dict().items()}
            A=s.Poly.from_dict({k:l*w for k,w in A0.items()},v,domain=R)+s.Poly.from_dict(shifted,v,domain=R)
        return A
    rawA=fixed(P,Q,9,3)
    assert rawA==P.prem(Q)
    rawB=fixed(Q,rawA,3,2)
    assert rawB==Q.prem(rawA)
    factor=R.convert(c**15*d**2*z**(15*m+2*n))
    expected=s.Poly.from_dict({k:factor*a for k,a in B.rep.to_dict().items()},v,domain=R)
    assert rawB==expected
    print(front, 'Q scale',factors[0],'P scale',factors[1],
          'raw remainder z shift above old raw',15*m+2*n,'integer scales units mod',prime,flush=True)
