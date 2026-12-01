"""Physical original shared-final exact places, both contacts treated separately."""
from pathlib import Path
HERE=Path(__file__).resolve().parent
# Lightweight shared helper from canonical third-site packet.
from importlib.util import module_from_spec,spec_from_file_location
spec=spec_from_file_location('pure_pair',HERE.parent/'erk12-twenty-f8-movable-old-r-third'/'verify.py')
u=module_from_spec(spec)
spec.loader.exec_module(u)

def contact(K,P,Q,sigma):
 T=P.gen()
 N=12*T*T-45*T+40;D=15*(T-2)**2;C=T*N-2*D
 K0=3*T*T*N*N-15*T*N*D+20*D*D
 L=[]
 for i in range(3):
    e=16*T*T*N**(i+1)*(N-D)*(N-sigma*D)*D**(2-i)-2**(i+1)*T**(2-i)*N**3*K0*(2-T)*(2-sigma*T)
    a,r=divmod(e,N*(N-D)*C)
    assert r.is_zero()
    L.append(a)
 q0,q1,q2=Q
 U=T*D*q2-(T*N+2*D)*q1+2*N*q0
 V0=120*T*(T-2)*(q1*D-q0*N)*(N-D)*(N-sigma*D)+N*N*K0*(q1*T-2*q0)*(2-sigma*T)
 V,r=divmod(V0,C);assert r.is_zero()
 V,r=divmod(V-48*(sigma-1)*U,T-2);assert r.is_zero()
 V,r=divmod(V-72*(sigma-1)*(T-3)*U,N-D);assert r.is_zero()
 deps=[(U,3),(V,6),(q0*L[1]-q1*L[0],9),(q0*L[2]-q2*L[0],9),(q1*L[2]-q2*L[1],8)]
 if not any(f.degree()==n for f,n in deps):return 'horizon lead'
 g=U
 for f,n in deps[1:]:g=g.gcd(f)
 if g.degree()!=0:return 'horizon contact'+str(g.degree())
 return None
