from functools import reduce
from hashlib import sha256
from math import gcd
from pathlib import Path
from flint import fmpz_mod_poly_ctx

base = Path(__file__).resolve().parent.parent
filled, source, model = (base/n for n in (
    'erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-odd-no-old-marker-shallow-filled-fixed-selector',
    'erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-odd-no-old-marker-shallow-filled-factor-projection',
    'erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-generic-finite-scales',
))

def verify(path,h):
    assert sha256(path.read_bytes()).hexdigest() == h, path

verify(filled/'SHA256SUMS','c7015123b3b2608c3d69ccf9d2485adebdda554ce9e0b17f40305ca6464e2e1e')
verify(filled/'OBSERVED.txt','ae5854261daed77089e5ccd6beac206e24c7b9b3d50ec7dec45499dda202c118')
verify(filled/'RECEIPT.sha256','72275a4b82e97ff5b02791231fffd05476835b461b690cc4bb2d6d944e5c3f81')
verify(source/'SHA256SUMS','7f9183fb49b48e6bed3a3f8b99ac6ef54fa84de23b9e63f337deaff6af72d48f')
verify(model/'SHA256SUMS','7452359a978a0ffa796766fa828603f42c67e7065e08f25fd7b9268b2109e5d9')
verify(model/'replay.py','60832ed403fee3b42f985bf6d50b88ed2a128916cf5ec74596a08aeb426ea9c3')

p = 47
U = fmpz_mod_poly_ctx(p)
t = U.gen()
h = U([9,7,22,20,44,26,12,14,41,43,40,30,1,1])

def powmod(x,n):
    y = U(1)
    while n:
        if n&1:
            y = (y*x)%h
        n >>= 1
        x = (x*x)%h
    return y

assert h.degree() == 13 and int(h[13]) == 1
x = t
for j in range(13):
    x = powmod(x,p)
    if j == 0:
        assert (x-t).gcd(h).degree() == 0
assert x == t

def inv(f):
    a,b = h,f%h
    x,y = U(0),U(1)
    while b.degree() >= 0:
        q,r = divmod(a,b)
        a,b,x,y = b,r,y,(x-q*y)%h
    assert a.degree()==0 and int(a[0]) != 0
    z = x*pow(int(a[0]),-1,p)%h
    assert z*f%h == U(1)
    return z

def cc(f):
    return tuple(int(z) for z in f.coeffs())

A = 132*(2*t)**5-330*(2*t)**4+300*(2*t)**3-120*(2*t)**2+40*t-1
Qt = 528*t**4-528*t**3+180*t**2-24*t+1
L = -40*t*Qt
V0 = 20*t*t*Qt.derivative()
W = V0-L
Ct = 5*t**5+8*t**4+11*t**3+36*t**2+t+7
T0 = 6-40*t
E0 = L*(7*T0-8*Ct)+576*W**2
E1 = L*(7*(T0**2-8*L)-8*Ct*T0+32*(15*t-7)*W)
assert (t*A*L*(t-7)*(t-11)*(t-24)).gcd(h).degree() == 0
assert (8*L*E0**2-T0*E0*E1+E1**2)%h == U(0)
v = -E0*inv(E1)%h
observed_constant = U([24,37,29,23,3,1,20,2,45,15,10,29,33])
assert (v+observed_constant)%h == U(0)
assert (8*L*v*v+T0*v+1)%h == U(0)
assert (E0+E1*v)%h == U(0)
b0 = W*inv(L)%h
a = (15*t-7)*pow(2,-1,p)
assert (7*L*v**3+Ct*v**2+a*b0*v+9*b0*b0)%h == U(0)
N,D = 2*v%h,(1+v)%h
assert (v*D).gcd(h).degree() == 0
r = N*inv(D)%h
assert (r*(2-r)).gcd(h).degree() == 0 and (r-v*(2-r))%h == U(0)
print('one irreducible degree-13 scale field; derived v',cc(v),'actual residue r',cc(r),flush=True)

src = (model/'replay.py').read_text()
fence = '\nfac=G.factor()'
assert src.count(fence) == 1
head = src.split(fence,1)[0]
assert head.rstrip().endswith('G=sqs[0].n.gcd(sqs[1].n)')
values = {'__file__':str(model/'replay.py')}
exec(compile(head,str(model/'replay.py'),'exec'),values)
G,tt = values['G'],values['t0']
assert tuple(G.degrees()) == (127,36)
F = G//tt
assert tt*F == G and tuple(F.degrees()) == (126,36)
data = F.to_dict()
content = reduce(gcd,(int(a) for a in data.values()),0)
assert content>0 and len(data)<=127*37

def powers(x,n):
    a=[U(1)]
    for _ in range(n):
        a.append(a[-1]*x%h)
    return a

tp,np,dp = powers(t,126),powers(N,36),powers(D,36)
f0=U(0)
for (i,j),coeff in data.items():
    i,j=int(i),int(j)
    assert 0<=i<=126 and 0<=j<=36
    c=int(coeff)//content%47
    if c != 0:
        f0=(f0+c*tp[i]*np[j]*dp[36-j])%h
print('canonical F degree',tuple(F.degrees()),'cleared fixed-field remainder',cc(f0),
      'nonzero',f0.degree()>=0,flush=True)
