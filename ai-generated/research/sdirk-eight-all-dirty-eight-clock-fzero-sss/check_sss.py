#!/usr/bin/env python3
# Exact rational-function projection over the single Gaussian quadratic field.
from sympy import QQ, sqrt
from sympy.polys.fields import field
from sympy.polys.rings import ring

K = QQ.algebraic_field(sqrt(15))
UF, u = field("u", K)
UR = UF.ring
YR, y = ring("y", UF)
a = UF(K.convert(sqrt(15)/5))

def poly_at(p, x):
    return sum((c if not k else c*x**k for (k,), c in p.items()),UF.zero)

def numerator(q):
    return UF(q).numer

def det_numerator(a,b,c,d):
    # Use the explicitly cleared denominator (all factors paid in safe()).
    return (a.numer*b.numer*c.denom*d.denom
              - c.numer*d.numer*a.denom*b.denom)

def interpolate(xs, vs):
    p = YR.zero
    for i, (xi, vi) in enumerate(zip(xs, vs)):
        q = YR.one
        for j, xj in enumerate(xs):
            if i != j:
                q = q * (y - xj) / (xi - xj)
        p += q * vi
    return p

# A coprime good-place reduction only certifies an EXACT char-zero unit gcd.
# When a good place does not immediately certify coprimality, run the exact gcd.
def good_units_gcd(f, g):
    if f.degree() == 0 or (g and g.degree() == 0):
        return True
    if not f or not g:
        return False
    for prime in (11, 17, 31, 43, 59, 71, 101, 109, 113, 139, 151, 167):
        root = next((j for j in range(prime) if (j*j-15)%prime == 0),None)
        if root is None:
            continue
        def reduce(poly):
            out = [0]*(poly.degree()+1)
            for (k,),c in poly.items():
                for q0 in c.to_list():
                    n,d = int(q0.numerator),int(q0.denominator)
                    out[k] = (out[k]*root+n*pow(d,-1,prime))%prime
            return out
        try:
            fp,gp=reduce(f),reduce(g)
        except ValueError:
            continue
        if not fp[-1]:    # f's full nominal degree must survive.
            continue
        while gp and gp[-1] == 0:
            gp.pop()
        while gp:
            inv=pow(gp[-1],-1,prime)
            while len(fp) >= len(gp):
                t0=fp[-1]*inv%prime
                n0=len(fp)-len(gp)
                for i,c in enumerate(gp):
                    fp[n0+i]=(fp[n0+i]-t0*c)%prime
                while fp and fp[-1] == 0:
                    fp.pop()
            fp,gp=gp,fp
        if len(fp) == 1:
            return True
    return False

def get_gcd(f,g):
    return UR.one if good_units_gcd(f,g) else f.gcd(g)

def strip(poly, guard):
    if not poly:
        raise ValueError("zero projection requires an independent branch")
    for gf in guard:
        while poly.degree() > 0:
            g=get_gcd(poly,gf)
            if g.degree() == 0:
                break
            poly=poly.exquo(g)
    return poly.monic()

def guards(*items):
    out=tuple(numerator(q) for q in items)
    assert all(out)
    return out

def safe(guard, *items):
    for q in items:
        assert strip(UF(q).denom, guard).degree() == 0

k = 1 + 2*u - u*u
den = -2 + u + 4*u*u - u**3
r = 2*u*(3*u - 2)/den
q = 1 + 4*u - 4*u*u + 2*r*u
p = -(2*u*u - 6*u + 3)/(3*u - 2)
v = -(u - 1)**2/((3*u - 2)*(u*u - 2*u - 1))
xs = (UF.zero, u, 2*u)
gs = (UF.one/2, k/2, q/2)
gL, gM = y+1/p, 2*(1+v*y)/p
for x, g in zip(xs, gs):
    assert not (poly_at(gL, x) - g*poly_at(gM, x))
h = -1/p
T = interpolate(xs, gs)
J = YR.from_dict({(k+1,): c/(k+1) for (k,),c in T.items()})
J -= poly_at(J, -1)
qa = 2*poly_at(J, 0)
qb = (2*poly_at(J, u)/k-qa)/u
Qaff = qa + qb*y
assert not (poly_at(Qaff, 2*u)*gs[2] - poly_at(J, 2*u))
H = (Qaff-1)*gL - (J-T)*gM
y4 = (4*u*u-5*u+2)/(u-1)**2
Hexpected = YR.one
for qx in (*xs,y4):
    Hexpected *= (y-qx)
assert not (H - H[(4,)]*Hexpected)
base = guards(u,u-1,u-2,2*u-1,3*u-2,2*u*u-6*u+3,k,den,q,p-v)
safe(base, h, y4, qa, qb, *gL.values(), *gM.values(), *T.values(), *J.values(), H[(4,)])
assert strip(numerator(H[(4,)]),base).degree() == 0

for missing in (UF.zero, a):
    print("missing",
          "central" if not missing else "noncentral", flush=True)
    others = [x for x in (UF.zero,a,-a) if x-missing]
    m = (1+h)/(1+missing)
    assert m
    t = y+1-m
    L4 = t**4 - (6*m*m/7)*t**2 + 3*m**4/35
    Ds = [(1+other)*m-1 for other in others]
    sample = interpolate(xs,[poly_at(L4,x)/g for x,g in zip(xs,gs)])
    Mprime = gM[(1,)]
    Mh = poly_at(gM,h)
    fixed = (4-m)*Mprime+(10*missing/m)*(1-m/9)*Mh
    def trace_a(A):
        return -35*((6-m)*poly_at(A,m-1)+(6-5*m/3)*m*m*A[(2,)])/(12*m**4)
    E0, E1 = fixed+trace_a(sample), -trace_a(T)
    safe(base, E0, E1)
    trace_lost = strip(get_gcd(numerator(E0),numerator(E1)), base)
    print(" trace genuine rank loss",trace_lost.degree(), flush=True)
    assert trace_lost.degree() == 0

    def Slinear(x):
        l4,l,mm,aa,tt=[poly_at(f,x) for f in (L4,gL,gM,sample,T)]
        return (l4*mm**2-aa*mm*l, tt*mm*l-l*l)

    def Dlinear(x):
        alpha,beta=poly_at(Qaff-1,x),poly_at(J-T,x)
        lt,aa,tt=[poly_at(f,x) for f in (L4,sample,T)]
        return (lt*alpha**2-aa*alpha*beta, tt*alpha*beta-beta**2)

    yR=2*m-2
    fourthSguards = (poly_at(gL,y4),poly_at(gM,y4),*(y4-x for x in (*xs,*Ds)))
    rearSguards = (poly_at(gL,yR),poly_at(gM,yR),*(yR-x for x in (*xs,*Ds)))
    T0,T1 = Slinear(yR)
    firstD_guards=tuple(x-d for x in xs for d in Ds)
    safe(base,T0,T1,m,*Ds,yR,*firstD_guards,*fourthSguards,*rearSguards)
    cT = T[(2,)]*gM[(1,)]
    fT = YR.one
    for x0 in xs:
        fT *= y-x0
    assert not (T*gM-gL-cT*fT)
    assert strip(numerator(cT),base).degree() == 0
    rearSbase = base+guards(*rearSguards,T1,*firstD_guards)
    rearSproject = strip(det_numerator(E0,T1,E1,T0), rearSbase)
    print(" rear S project",rearSproject.degree(), flush=True)
    for front4, (Z0,Z1), extra in [
         ("S", Slinear(y4),(*fourthSguards,y4-yR)),
         ("D1",Dlinear(Ds[0]),()),
         ("D2",Dlinear(Ds[1]),())]:
        safe(base,Z0,Z1,*extra)
        guard=rearSbase+guards(*extra)
        rem=strip(get_gcd(strip(rearSproject,guard), det_numerator(Z0,T1,Z1,T0)),guard)
        print(" rear S / fourth",front4,rem.degree(), flush=True)
        assert rem.degree() == 0
