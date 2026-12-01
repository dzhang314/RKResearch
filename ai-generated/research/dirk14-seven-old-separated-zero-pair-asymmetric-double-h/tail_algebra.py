"""Degree-preserving exact rational identity for the original double-h contact."""
from sympy.polys.fields import field
from sympy import QQ

def exact():
    F,y,z,v=field("y,z,v",QQ)
    O=F.one
    la=2*(3-y)*(1-y)/3
    Hy=-y*y/(4*(1-y))
    Hz=z*z*(3*y-z)/(12*(1-y)*(y/3-z))
    I=lambda t,a,b:-t*t*(t*t-2*t*(a+b)+6*a*b)/12
    ry=(1-y)*(2+2*y-y*y)
    rz=(1+y+z)*la-I(z,y,O)/Hz
    C=ry+(rz-ry)*(v-y)/(z-y)-(v+y+z)*la-2*(1-v)*(1-y)*(1-z)
    Q=3*v*(y*y+z*z)-14*v*y*z+y*z*(y+z)
    assert C==(1-y)*Q/(3*(3*y-z))
    Hv=-I(v,y,z)/C
    vv=[y,z,v];hs=[Hy,Hz,Hv]
    co=[F.zero]*3
    for j,t in enumerate(vv):
        a,b=[u for i,u in enumerate(vv)if i!=j]
        scale=hs[j]/((t-a)*(t-b))
        co=[a+b*scale for a,b in zip(co,(a*b,-(a+b),O))]
    ev=lambda t:co[0]+co[1]*t+co[2]*t*t
    assert [ev(t)for t in vv]==hs
    JP=lambda t:t*(co[0]+t*(co[1]/2+t*co[2]/3))
    J0,J1=JP(y)/Hy,JP(z)/Hz
    # No division by the third marker Hv.
    raw=JP(v)-Hv*(J0+(v-y)*(J1-J0)/(z-y))
    G=v*(y*y-6*y*z+z*z)+2*y*z*(y+z)
    assert raw==3*(z-v)*(y-v)*v*v*G*G/(8*(y-3*z)*(y-1)*Q*Q)
    print("Exact rational double-h factor: only the squared Phi gate remains on live contacts; no division by h_v.",flush=True)
