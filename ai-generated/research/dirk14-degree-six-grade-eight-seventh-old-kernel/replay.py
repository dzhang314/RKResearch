"""Exact original old-kernel contacts for a separated seventh."""
from contextlib import redirect_stdout
from fractions import Fraction
from io import StringIO
from pathlib import Path
from runpy import run_path

from flint import arb
from sympy import Poly, Rational, cancel, interpolate

root = Path(__file__).resolve().parent.parent
with redirect_stdout(StringIO()):
    old = run_path(str(root/"dirk14-degree-six-disjoint-origin-jacobi-old-root/replay.py"))
    head = run_path(str(root/"dirk14-degree-six-independent-grade-eight-seventh/replay.py"))

Q, O, I = (old[k] for k in ("Q", "O", "I"))
p, q = old["basis"]
w, s, F, Pi = (head[k] for k in ("w", "s", "F", "pivot_poly"))
a, b, c = (head[k] for k in ("aa", "bb", "cc"))
hs, us, xs = [[F.to_sympy(v) for v in head[k][:6]] for k in ("H", "U", "X")]
cut = lambda v: cancel(v, extension=s).expand()
hp = cut((-c[0]*b[1]+c[1]*b[0])*Pi/head["pivot"])
up = cut((-a[0]*c[1]+a[1]*c[0])*Pi/head["pivot"])
assert Poly(hp,w,extension=s).degree() == 5
assert Poly(up,w,extension=s).degree() == 8
assert Poly(Pi,w,extension=s).gcd(Poly(hp,w,extension=s)).degree() == 0
Lam = Poly(w*(w-1)*(w-2)*(w-3)*(w-Rational(3,2))*(w-4),w,extension=s)
assert all(not Poly(Pi,w,extension=s).eval(x) == 0 for x in xs)
assert all(F.from_sympy(hp.subs(w,x)-h*Pi.subs(w,x)) == F.zero for x,h in zip(xs,hs))
assert all(F.from_sympy(up.subs(w,x)-u*Pi.subs(w,x)) == F.zero for x,u in zip(xs,us))
assert all(h != 0 for h in hs[1:5]) and us[5] != 0

reds, qs, als = [], [], []
for j in range(1,7):
    g = interpolate([(x,-x**j/h) for x,h in zip(xs[1:5],hs[1:5])],w)
    alpha = cut(-(xs[5]**j+hs[5]*g.subs(w,xs[5]))/us[5])
    quo, rem = Poly(w**j*Pi+g*hp+alpha*up,w,extension=s).div(Lam)
    assert rem.is_zero and quo.degree() <= 2
    reds.append([quo.nth(k) for k in range(3)])
    qs.append(g)
    als.append(alpha)
assert reds[0][0] == (-79+5*s)/54
assert all(r[0] == 0 for r in reds[1:])
assert all(F.from_sympy(sum(r[k]*Rational(3,2)**k for k in range(3))) == F.zero
           for r in reds[:2])

sqrt241 = Q(241).sqrt()
def lift(e):
    e = F.to_sympy(F.from_sympy(e)).expand()
    c = e.coeff(s)
    return Q(str(e-c*s)) + sqrt241*Q(str(c))

reds = [[lift(t) for t in row] for row in reds]
ev = old["ev"]

def mul(a,b):
    c = [O]*(len(a)+len(b)-1)
    for j,x in enumerate(a):
        for k,y in enumerate(b):
            c[j+k] += x*y
    return c

def scale(a,b):
    return [x*b for x in a]

def add(*args):
    return [sum((p[j] for p in args if j<len(p)),O) for j in range(max(map(len,args)))]

def rem(a,b):
    a = list(a)
    while len(a)>=len(b):
        assert 0 not in b[-1]
        r = a[-1]/b[-1]
        k = len(a)-len(b)
        for j in range(len(b)-1):
            a[j+k] -= r*b[j]
        a.pop()
    return a

def sign(x):
    assert 0 not in x, x
    return 1 if x>0 else -1

def gcd_chain(a,b):
    while b:
        assert 0 not in b[-1]
        a,b=b,rem(a,b)
    return a

assert 0 not in p[1] and 0 not in q[1] and 0 not in reds[0][0]
AA, BB = [[p[k]*reds[k-1][j] for k in range(1,6)] for j in (2,1)]
CC = p[1]*reds[0][0]
EE, FF = [[(q[1]*p[k]-p[1]*q[k])*reds[k-1][j] for k in range(2,7)] for j in (2,1)]
assert 0 not in EE[-1] and 0 not in FF[-1] and len(gcd_chain(EE,FF)) == 1
pol = add(mul(AA,mul(FF,FF)),scale(mul(BB,mul(FF,EE)),-1),scale(mul(EE,EE),CC))
assert len(pol) == 13 and 0 not in pol[-1]
assert 0 in pol[0]  # its exact vanishing follows from the two universal roots 3/2 above
pol = pol[1:]       # eta=0 is not a legal dilation
assert 0 not in pol[0]
print("Exact degree-eleven separated seventh equation after removing eta=0; height and affine simultaneous poles excluded.")

def sturm(p):
    ds = [p,[k*x for k,x in enumerate(p) if k]]
    while len(ds[-1])>1:
        q = scale(rem(ds[-2],ds[-1]),-1)
        d = abs(q[-1])
        assert 0 not in d
        ds.append([x/d for x in q])
    return ds

def variation(ss):
    return sum(a!=b for a,b in zip(ss,ss[1:]))

st = sturm(pol)
vneg = variation([sign(q[-1])*(-1)**(len(q)-1) for q in st])
vpos = variation([sign(q[-1]) for q in st])
ve = lambda a:variation([sign(ev(p,Q(a))) for p in st])
bound = 1
while ve(-bound)!=vneg or ve(bound)!=vpos:
    bound *= 2
    assert bound <= 128

def isolate(lo,hi,vl,vh):
    if vl == vh:
        return []
    if vl == vh+1 and hi-lo<Fraction(1,10**40):
        return [(lo,hi)]
    m=(lo+hi)/2
    vm=ve(m)
    return isolate(lo,m,vl,vm)+isolate(m,hi,vm,vh)

boxes = isolate(Fraction(-bound),Fraction(bound),vneg,vpos)
print("Exact Sturm signs (−∞,+∞), bound, #isolations:",vneg,vpos,bound,len(boxes))
POL = lambda f:[lift(Poly(f,w,extension=s).nth(j)) for j in range(Poly(f,w,extension=s).degree()+1)]
PiA,hpA,upA = map(POL,(Pi,hp,up))
lc=[Q(str(a)) for a in xs]
pins = old["sites"]
candidates = []
for l,r in boxes:
    z=Q(l).union(Q(r))
    assert 0 not in z and 0 not in ev(EE,z)
    g=-ev(FF,z)/ev(EE,z)
    guards = [g-a for a in lc]+[ev(PiA,g),ev(hpA,g),ev(upA,g)]
    new = [Q(0)]+[z*x for x in lc[1:]]+[z*g]
    guards += [x-y for x in new for y in pins]
    assert len(guards) == 44 and all(0 not in a for a in guards)
    candidates.append((z,g))
assert len(candidates) == 7
print("All 7 roots give separated literal sevenths, both h and U live, and no physical old-new clock collision; 44 outward guards each.")
