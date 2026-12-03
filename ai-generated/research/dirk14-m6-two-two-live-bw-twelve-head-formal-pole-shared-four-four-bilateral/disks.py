"""Point proposals and independent Arb or stdlib Taylor–Rouché disk validation."""
from fractions import Fraction as F

def sign_geometry(cs,r):
    r=F(r)
    vals=[(F(x),F(y)) for x,y in cs]
    assert all(y==0 or abs(y)>r for x,y in vals)
    for i,(x,y) in enumerate(vals):
        assert all((x-u)**2+(y-v)**2>4*r*r for u,v in vals[:i])

def fast_valid(co,centers,rad):
    import flint as L
    r=L.arb(rad)
    def absup(z):return z.abs_upper()
    def abslow(z):return z.abs_lower()
    def ev(cs,z):
        s=0
        for c in cs[::-1]:s=s*z+c
        return s
    d=[i*c for i,c in enumerate(co) if i]
    d2=[i*absup(c) for i,c in enumerate(d) if i]
    for a,b in centers:
        x,y=L.arb(a),L.arb(b)
        z=L.acb(x,y)
        u,v=ev(co,z),ev(d,z)
        upper=absup(u.real)+absup(u.imag)
        lo=max(abslow(v.real),abslow(v.imag))
        dd=ev(d2,absup(x)+absup(y)+r)
        if not upper+r*r*dd/2<r*lo:return False
    return True

def validate(G,mode,p,entry):
    rad,cs=entry
    assert len(p.c)==len(cs)+1 and G["nz"](p.c[-1])
    if mode=="direct":
        from rational_intervals import certify_roots
        certify_roots(p.c,cs,rad)
    else:
        sign_geometry(cs,rad)
        assert fast_valid(p.c,cs,rad)
    return [G["center"](x,rad) for x,y in cs if F(y)==0]

def propose(p,kind):
    import flint as L
    point=L.acb_poly([v.mid() for v in p.c])
    xs=point.roots(L.arb("1e-67"),5000)
    assert len(xs)==len(p.c)-1
    xs=sorted(xs,key=lambda z:(float(z.real),float(z.imag)))
    def mid(v):return v.mid().str(84,radius=False,more=True)
    cs=[[mid(z.real),"0" if z.imag.contains(0) else mid(z.imag)] for z in xs]
    for e in list(range(58,14,-3))+list(range(14,5,-1)):
        r="1e-"+str(e)
        try:sign_geometry(cs,r)
        except AssertionError:continue
        if fast_valid(p.c,cs,r):
            return [r,cs]
    raise RuntimeError((kind,cs,[(str(c.mid()),str(c.rad())) for c in p.c]))
