"""Exact next true double-h tail contact after the Phi-compatible last three."""
from sympy.polys.fields import field
from sympy.polys.rings import ring
from sympy import QQ
from functools import reduce

def derive():
    F,y,z=field("y,z",QQ)
    Z,O=F.zero,F.one
    P,T=ring("T",F)
    I=lambda t,a,b:-t*t*(t*t-2*t*(a+b)+6*a*b)/12
    v=2*y*z*(y+z)/(6*y*z-y*y-z*z)
    Q=y*z*(4*v-5*(y+z))
    lad=2*(3-y)*(1-y)/3
    Hy=-y*y/(4*(1-y))
    Hz=z*z*(3*y-z)/(12*(1-y)*(y/3-z))
    Hv=-I(v,y,z)*3*(3*y-z)/((1-y)*Q)
    pts=[y,z,v];hh=[Hy,Hz,Hv]
    prod=lambda xs:reduce(lambda a,b:a*b,xs,P.one)
    val=lambda p,u:sum((u**i*a for (i,),a in p.items()),Z)
    JP=lambda H:P.from_dict({(i+1,):a/(i+1)for (i,),a in H.items()})
    f=prod(T-u for u in pts)
    R=P.zero
    for i,u in enumerate(pts):
        m=prod(T-w for j,w in enumerate(pts)if j!=i)
        R+=m*(hh[i]/val(m,u))
    gg=lambda u:val(JP(R),u)/val(R,u)
    g0,g1=gg(y),gg(z)
    a=(T-y)*((g1-g0)/(z-y))+g0
    ry=(1-y)*(2+2*y-y*y)
    rz=(1+y+z)*lad-I(z,y,O)/Hz
    ell=(T-y)*((rz-ry)/(z-y))+ry
    b=P.one*(2*val(f,O)+lad*(y+z+v))-ell
    assert all(val(JP(f),u)==val(b,u)*h for u,h in zip(pts,hh))
    A,aa=divmod(JP(R)-a*R,f)
    B,bb=divmod(JP(f)-a*f-b*R,f)
    assert not aa and not bb and A.degree()==0 and B.degree()<=1
    ds=B*B+4*A*b
    goal=(T*T*(y*y-14*y*z+z*z)**2
          -T*(4*y*z*(y+z)*(17*y*y-46*y*z+17*z*z))
          +4*y*y*z*z*(y+z)*(y+z))
    scale=16*(y-3*z)**2*(3*y-z)**2
    assert ds*scale==goal
    print("Fourth-last actual contact: A+tB(w)-t²C(w), exact normalized quadratic discriminant.",flush=True)
    return R,A,B,b,ds

if __name__=="__main__":
    derive()
