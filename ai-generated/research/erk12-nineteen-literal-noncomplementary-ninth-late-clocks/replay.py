"""Fixed late-miss early-clock algebra for actual raw6 and raw7."""
from importlib.util import module_from_spec,spec_from_file_location
from itertools import permutations
from math import prod
from pathlib import Path
from flint import nmod_poly
import sys

sys.dont_write_bytecode=True
source=(Path(__file__).resolve().parents[1]
        /"erk12-nineteen-quiet-complementary-packed-donors"/"replay.py")
spec=spec_from_file_location("packed_donors",source)
A=module_from_spec(spec)
spec.loader.exec_module(A)
A.SPLITS[1013]=(347,468,507,546,667)
A.SPLITS[1549]=(238,392,775,1158,1312)


def data(x,theta,prime):
    def poly(v):
        return nmod_poly([A.md(a,prime) for a in v],prime)
    X=poly([0,1])
    H=A.divlin(A.divlin(A.D,x),theta)
    j1=A.unit(A.ev(A.J([0,*H]),x),prime)
    j2=A.unit(A.ev(A.J([0,0,*H]),x),prime)
    p=A.unit(j2/j1,prime)
    t=p/2
    beta1=(A.ev(A.J(H),x)-j1/p)/A.unit(H[0],prime)
    num=poly([t**3])*poly(H)+poly([A.ev(H,t)])*X*X*(X-poly([p]))
    q,r=divmod(num,X-poly([t]))
    assert not r and q.degree()==2
    P=A.mul_lin(A.mul_lin(A.mul_lin([1],t),p),x)
    j0,jx,jxx=(A.ev(A.J([0]*k+P),x) for k in range(3))
    D,N=poly([jx,beta1*P[0]-j0]),poly([jxx,-jx])
    return poly,X,H,p,t,q,D,N


def norm(r,q,prime):
    x=nmod_poly([0,1],prime)
    u,v=r%q,(r*x)%q
    return (int(u[0])*int(v[1])-int(u[1])*int(v[0]))%prime


def check(prime,expected):
    rows=[]
    for x,theta in permutations(A.split(prime),2):
        _,_,_,_,_,q,D,N=data(x,theta,prime)
        vals=(int(q.leading_coefficient()),norm(D,q,prime),norm(N,q,prime))
        assert all(vals)
        rows.append(vals)
    assert len(rows)==20 and tuple(prod(v)%prime for v in zip(*rows))==expected
    print(f"20 actual raw-clock quadratic leaders and guards: {expected} mod {prime}")


if __name__=="__main__":
    for p,expected in ((181,(22,144,82)),(479,(368,151,152)),
                       (1013,(198,29,631)),(1549,(759,835,235))):
        check(p,expected)
