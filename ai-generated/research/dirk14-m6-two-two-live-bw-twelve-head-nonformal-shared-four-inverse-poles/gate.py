#!/usr/bin/env python3
"""Exact degree-60 guarded inverse pole relation."""
from fractions import Fraction as F
from hashlib import sha256
import json
import sys
from direct_number import D,trim,pmul,pexact,interpolate
from direct_rf import R
assert sys.argv[1:] in ([],["fast"],["direct"])
direct=sys.argv[1:]==["direct"]
x=R([0,1])
q=x*x-4*x+1; d=5*x*x-14*x+5; G=x*x-3*x+1
y=-x*(x+1)/q
u=-x*(x-2)*(x+1)*(2*x-1)/((x-1)**2*q)
Rx=x**3*(x-2)/(1-2*x)
Ry=x**3*(x-2)*(x+1)**2*d/q**4
S6=2*x**6-10*x**5+21*x**4-30*x**3+21*x**2-10*x+2
Ru=x**3*(x-2)**3*(x+1)**2*(2*x-1)**2*d*S6/((x-1)**10*q**4)
A4=x**4-4*x**3+7*x*x-9*x+3
B4=3*x**4-9*x**3+7*x*x-4*x+1

def P3(z): return z**4/4-(1+x)*z**3/3+x*z*z/2
def P4(z): return z**5/5-(1+x+y)*z**4/4+(x+y+x*y)*z**3/3-x*y*z*z/2
def Phi(z): return (6*(1-x)**2*z-x*(x+1))/(5*(1-2*x)*(2-x))
assert P3(y)/P3(R(1))==Ry
assert P4(u)/((Phi(u)-y)*P3(R(1)))==Ru
assert Phi(u)-y==-3*x*(x+1)*G/(5*(x-2)*(2*x-1)*q)
assert P4(u)==-x**4*(x-2)**2*(x+1)**3*(2*x-1)**2*G*d*S6/(20*(x-1)**10*q**5)
assert u-x==-x*A4/((x-1)**2*q) and u-1==-B4/((x-1)**2*q)
assert sum(D[i]*(1-x)**i for i in range(7))==R(D)

def coeff(Z,RZ,den,exc):
    out=[]
    for i in range(6):
        c=den*((x-1)*Z**i/RZ-(Z-1)*x**i/Rx+Z-x)/exc
        assert c.q==(1,) and all(v.denominator==1 for v in c.p)
        out.append(c.p)
    return out
B1=coeff(y,Ry,x**3*(x+1)**2*q*d,(x-1)**3*(2*x-1))
B2=coeff(u,Ru,x**3*(x-2)**3*(x-1)*(x+1)**2*(2*x-1)**2*q*d*S6,A4*B4)
excluded=(x**20*(x-1)**2*(x+1)**13*q**5).p
assert max(map(len,B1))==8 and max(map(len,B2))==16 and len(excluded)==46
assert R(B1[5])==-10*x**4*(x+1)**3

if direct:
    result=interpolate(B1,B2,110)
else:
    import flint as Flt
    ctx=Flt.fmpz_mpoly_ctx.get(('t','x','a'),'lex')
    t,x,a=ctx.gens()
    fi=[sum(int(D[k])*a**(k-1-i) for k in range(i+1,7)) for i in range(6)]
    def form(B):
        return sum(t**i*fi[i]*sum(int(c)*x**j for j,c in enumerate(z)) for i,z in enumerate(B))
    res=form(B1).resultant(form(B2),'t')
    layer={}
    for (i,j,k),coeff in res.to_dict().items():
        assert i==0
        z=layer.setdefault(j,[0]*51)
        z[k]=int(coeff)
    result=[Flt.fmpq_poly() for _ in range(6)]
    mod=Flt.fmpq_poly([int(v) for v in D])
    for j,c in layer.items():
        for k,v in enumerate(Flt.fmpq_poly(c)%mod):
            result[k]+=Flt.fmpq_poly([0]*j+[v])
    result=[trim(F(str(v)) for v in p) for p in result]
assert max(map(len,result))==106
out=[pexact(P,excluded) for P in result]
assert max(map(len,out))==61
assert all(pmul(q,excluded)==r for q,r in zip(out,result))
data=[[str(c) for c in poly] for poly in out]
print("Exact degree 105 in the original degree-six field; removed fixed degree 45; residual coefficient SHA256",
      sha256(json.dumps(data,separators=(',',':')).encode()).hexdigest())

def modops(p):
    def norm(a):
        a=[int(v)%p for v in a]
        while a and not a[-1]: a.pop()
        return a
    def mul(a,b):
        c=[0]*max(0,len(a)+len(b)-1)
        for i,u in enumerate(a):
            for j,v in enumerate(b):c[i+j]+=u*v
        return norm(c)
    def sub(a,b):
        return norm((a[i] if i<len(a) else 0)-(b[i] if i<len(b) else 0)
                    for i in range(max(len(a),len(b))))
    def rem(a,b):
        a=norm(a); b=norm(b)
        v=pow(b[-1],-1,p)
        while len(a)>=len(b):
            j=len(a)-len(b)
            c=a[-1]*v%p
            a=sub(a,[0]*j+[c*u for u in b])
        return a
    def gcd(a,b):
        while b: a,b=b,rem(a,b)
        return norm([u*pow(a[-1],-1,p) for u in a])
    def powrem(a,n,d):
        u=[1]
        while n:
            if n%2:u=rem(mul(u,a),d)
            n//=2
            if n:a=rem(mul(a,a),d)
        return u
    def ev(a,x):
        r=0
        for u in a[::-1]:r=(r*x+u)%p
        return r
    return norm,mul,sub,rem,gcd,powrem,ev

norm,mul,sub,rem,gcd,powrem,ev=modops(31)
d=norm(D); A=[0,1]
z=A
for j in range(1,7):
    z=powrem(z,31,d)
    if j in (2,3):assert gcd(sub(z,A),d)==[1]
assert z==A
print("D is irreducible by the exact degree-six Frobenius test at 31.")

for p in (1237,1361):
    norm,mul,sub,rem,gcd,powrem,ev=modops(p)
    d=norm(D); roots=[j for j in range(p) if ev(d,j)==0]
    assert len(roots)==6 and d[-1]
    def qmod(z):
        assert z.denominator%p
        return z.numerator*pow(z.denominator,-1,p)%p
    checks=[]
    for a in roots:
        R=norm([sum(qmod(poly[j])*pow(a,i,p) for i,poly in enumerate(out) if j<len(poly))
                for j in range(61)])
        assert len(R)==61
        assert gcd(R,norm([i*R[i] for i in range(1,len(R))]))==[1]
        v=ev(R,3)
        assert v
        checks.append(v)
    print(f"Complete split prime {p}: six degree-60 squarefree residuals, values at x=3 {checks}.")
