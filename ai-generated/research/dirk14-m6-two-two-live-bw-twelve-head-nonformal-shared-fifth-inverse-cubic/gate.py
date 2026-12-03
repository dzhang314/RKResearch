#!/usr/bin/env python3
"""Exact fifth inverse-head cubic from four actual interpolation reads."""
import sys
assert sys.argv[1:] in ([],["fast"],["direct"])
direct=sys.argv[1:]==["direct"]
if direct:
    from direct_rf import R,gcd,trim
    x=R([0,1]); one=R(1)
    norm=lambda a:a
    def good(a): return a==0
else:
    import sympy as S
    x=S.symbols("x"); one=S.Rational(1)
    norm=S.cancel
    def good(a): return S.cancel(a)==0
def add(a,b):
    return [norm((a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0))
            for i in range(max(len(a),len(b)))]
def mul(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,u in enumerate(a):
        for j,v in enumerate(b): c[i+j]+=u*v
    return [norm(z) for z in c]
def cmul(c,a): return [norm(c*t) for t in a]
def sub(a,b): return add(a,cmul(-1,b))
def I(a): return [0]+[norm(x*one/(k+1)) for k,x in enumerate(a)]
def at(a,s):
    z=0
    for c in a[::-1]: z=norm(s*z+c)
    return z
def lag(nodes, vals):
    out=[0]
    for i,r in enumerate(nodes):
        a=[vals[i]]
        for j,q in enumerate(nodes):
            if i!=j: a=cmul(one/(r-q),mul(a,[-q,one]))
        out=add(out,a)
    return out
def eqp(p,q): return all(good(z) for z in sub(p,q))

Q=x*x-4*x+1; G=x*x-3*x+1; D=5*x*x-14*x+5
y=norm(-x*(x+1)/Q)
u=norm(-x*(x-2)*(x+1)*(2*x-1)/((x-1)**2*Q))
p3=mul(mul([0,one],[-one,one]),[-x,one])
p4=mul(p3,[-y,one])
p5=mul(p4,[-u,one])
j3=I(p3); j4=I(p4); j5=I(p5)
j4x=I([0]+p4); j5x=I([0]+p5)
phi=[norm(-x*(x+1)/(5*(1-2*x)*(2-x))),norm(6*(x-1)**2/(5*(1-2*x)*(2-x)))]
a1=[one,x,y]
psi=lag(a1,[norm(at(j4x,s)/at(j3,s)) for s in a1])
chi2=sub(psi,cmul(u,sub(phi,[y])))
t=norm(x+1/x)
S6=norm(x**3*(2*t**3-10*t*t+15*t-10))
assert good(at(sub(phi,[y]),u)+3*x*(x+1)*G/(5*(x-2)*(2*x-1)*Q))
ip4u_expected=-x**4*(x-2)**2*(x+1)**3*(2*x-1)**2*G*D*S6/(20*(x-1)**10*Q**5)
assert good(at(j4,u)-ip4u_expected)
vals=[norm(at(j5x,s)/at(j3,s)) for s in a1]
vals.append(norm(at(sub(phi,[y]),u)*at(j5x,u)/at(j4,u)))
chi3=lag(a1+[u], vals)
for s,v in zip(a1+[u],vals):
    assert good(at(chi3,s)-v)
print("Four exact original signed reads for the cubic multiplier; the fourth divisor is the actual guarded primitive.")
b=[-2980,8498,-9700,5273,-1360,134]
c=[27860,-86910,118428,-84654,32847,-6549,526]
d=[-740,2190,-2826,1677,-455,46]
degree2=4*t*t-15*t+8
F0=[3*(2*t-5)*at(d,t), -at(c,t)/y, 2*(t-2)*at(b,t)/y**2,
    -10*(t-2)**4*degree2/y**3]
pref=norm(x**9*(x+1)**3/(210*(x-2)*(2*x-1)*(x-1)**2*Q**2*G*D*S6))
want=cmul(pref,mul([0]+p5,F0))
got=sub(mul(chi2,j5x),mul(chi3,j5))
assert eqp(got,want)
if direct:
    assert gcd(trim(b),trim([8,-15,4]))==(one.p[0],)
else:
    z=S.symbols("z")
    assert S.gcd(sum(v*z**i for i,v in enumerate(b)),4*z*z-15*z+8)==1
print("Exact reciprocal fifth-clock cubic; the only real leading degeneration is quadratic, with no identically-zero fibre.")
