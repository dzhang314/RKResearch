"""Scalar polynomial circuit. Coefficients are ascending, with real exact/ball backends."""
D=(1,-27,225,-825,1485,-1287,429)
def add(a,b):
    c=[0]*max(len(a),len(b))
    for j,v in enumerate(a): c[j]+=v
    for j,v in enumerate(b): c[j]+=v
    return c
def scale(a,b):return [b*v for v in a]
def mul(a,b):
    c=[0]*(len(a)+len(b)-1)
    for j,v in enumerate(a):
        for k,w in enumerate(b): c[j+k]+=v*w
    return c
def at(a,z):
    p=0
    for c in a[::-1]:p=p*z+c
    return p
def primitive(a):return [0]+[v/(j+1) for j,v in enumerate(a)]
def divlin(a,z):
    # Quotient of ordinary division by X-z, regardless of remainder enclosure.
    q=[0]*(len(a)-1)
    r=0
    for j in range(len(a)-1,0,-1):
        r=a[j]+z*r
        q[j-1]=r
    return q
def interpolate(z,w):
    out=[0]
    for i,a in enumerate(z):
        p=[w[i]]
        for j,b in enumerate(z):
            if i!=j:p=mul(p,[-b/(a-b),1/(a-b)])
        out=add(out,p)
    return out

def fifth(val,x,u,nonzero):
    z0,z1=val(0),val(1)
    y=3*(x+1)/5
    assert all(nonzero(z) for z in (x,x-1,x+1,x-2,2*x-1,y,u))
    assert all(nonzero(z-w) for i,z in enumerate((z1,x,y,u))
               for w in (z1,x,y,u)[:i])
    p3=mul(mul([z0,z1],[-z1,z1]),[-x,z1])
    p4=mul(p3,[-y,z1])
    p5=mul(p4,[-u,z1])
    J3,J4,J5,J5x=primitive(p3),primitive(p4),primitive(p5),primitive([z0]+p5)
    a,b=at(J3,z1),at(J3,y)
    phi=6*(1-x)**2/(5*(x-2)*(2*x-1))
    assert nonzero(a) and nonzero(b) and nonzero(phi*u)
    psi=[z0,2*(-36*x+3)/175,2*(15*x-10)/175]
    V=b/a
    W=at(J4,u)/(a*phi*u)
    assert nonzero(V) and nonzero(W)
    chi2=add(psi,[z0,-u*phi])
    chi3=interpolate([z0,z1,y,u],[z0,at(J5x,z1)/a,at(J5x,y)/b,at(J5x,u)/(W*a)])
    det=add(mul(chi2,J5x),scale(mul(chi3,J5),-1))
    assert len(det)==10
    cubic=det[3:]
    for at_clock in (z1,y,u): cubic=divlin(cubic,at_clock)
    assert len(cubic)==4 and nonzero(cubic[-1])
    return y,V,W,chi2,J3,J5,cubic

def scale_poly(F,y,u,V,W):
    return [a*((y-1)*u**j-W*(u-1)*y**j/V+W*(u-y)) for j,a in enumerate(F)]
