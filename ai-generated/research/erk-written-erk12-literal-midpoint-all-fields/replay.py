"""Exact arithmetic for the complete ERK12 field transfer."""
from math import comb, isqrt, lcm
from sympy import Matrix, Poly, gcd, resultant, symbols

x, y = symbols("x y")
q = 6
scale = lcm(*range(1,13))
d = [k*(-1)**(q-k)*comb(q,k)*comb(q+k,k) for k in range(1,q+1)]
dx = sum(c*x**i for i,c in enumerate(d))
dy = dx.subs(x,y)
omitted = [sum(d[j]*y**(j-1-i) for j in range(i+1,6)) for i in range(5)]
V = sum(a*x**(i+2)*(scale//(i+2)) for i,a in enumerate(omitted))
W = sum(a*b*(scale//(i+j+2)-scale//(i+j+3))
        for i,a in enumerate(omitted) for j,b in enumerate(omitted))
sources = resultant(dx,V,x)
targets = resultant(dy,V,y)
A = int(resultant(dy,sources,y))
T = int(resultant(dy,V.subs(x,1),y))
M = int(resultant(dy,W,y))


def strip_tiny(v):
    v = abs(v)
    for p in (2,3,5,7,11):
        while v % p == 0:
            v //= p
    return v


bad = {283:2,293:2,11369:2,58913:1}
assert strip_tiny(A)==283**2*293**2*11369**2*58913
assert strip_tiny(T)==strip_tiny(M)==1
print("stripped matrix",strip_tiny(A),"terminal",strip_tiny(T),"mass",strip_tiny(M))


def gcddeg(f,g,var,p):
    return gcd(Poly(f,var,modulus=p),Poly(g,var,modulus=p)).degree()


for p,e in bad.items():
    assert all(p % i for i in range(2,isqrt(p)+1)) and T % p and M % p
    src = gcddeg(dy,sources,y,p)
    tgt = gcddeg(dx,targets,x,p)
    diag = gcddeg(dx,V.subs(y,x),x,p)
    assert src==tgt==e and diag==(2 if p==283 else 0)
    print("bad prime",p,"valuation",e,"source target diagonal",src,tgt,diag)


def ev(coef,a):
    v=0
    for c in reversed(coef):
        v=(v*a+c)%283
    return v


def omit(coef,a):
    out=list(coef[1:])
    for i in range(len(out)-2,-1,-1):
        out[i]=(out[i]+a*out[i+1])%283
    assert (coef[0]+a*out[0])%283==0
    return out


roots=[s for s in range(283) if ev(d,s)==0]
assert roots==[69,106,142,178,215]
zeros=[]
for y0 in roots:
    aq=[0]+omit(d,y0)
    primitive=[0]+[v*pow(i+1,-1,283)%283 for i,v in enumerate(aq)]
    for x0 in roots:
        if ev(primitive,x0)==0:
            zeros.append((x0,y0))
    if y0 not in (106,178):
        continue
    rows=[]
    for x0 in roots:
        if x0==y0: continue
        u=x0*x0*ev([i*d[i]%283 for i in range(1,len(d))],x0)%283
        coeff=ev(primitive,x0)
        rows.append([u,u*x0%283,-coeff,-coeff*x0%283])
    det=int(Matrix(rows).det())%283
    assert det=={106:150,178:86}[y0]
    print("283 affine pole determinant",y0,det)
assert zeros==[(106,106),(178,178)]
print("283 zeros",zeros)
