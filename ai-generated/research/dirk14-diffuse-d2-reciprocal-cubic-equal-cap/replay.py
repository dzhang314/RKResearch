#!/usr/bin/env python3
from fractions import Fraction as F
from hashlib import sha256
from itertools import permutations
from math import comb
from pathlib import Path
from flint import arb, arb_poly, ctx
import sympy as s
ctx.dps=195
R=Path(__file__).resolve().parents[1]
pins={
    "dirk14-diffuse-d2-reciprocal-cubic-eight":"ff441b82a1008f491fe67fc7211cdfb3c4c08157c5a61a29b9178c1940b81774",
    "dirk14-null-restore-projected-budget":"b0bfcaf33075b2e8b086b508760d17a1d210aa2e53097258347ddd2b03788522",
}
for d,h in pins.items():
    p=R/d;m=p/"SHA256SUMS"
    assert sha256(m.read_bytes()).hexdigest()==h
    for l in m.read_text().splitlines():
        g,f=l.split(maxsplit=1)
        assert sha256((p/f).read_bytes()).hexdigest()==g
x,y,a,b,c,d,e,f,t=s.symbols("x y a b c d e f t")
u=a+4*y
v=(-3*a*a-2*a*u+8*b+5*u*u)/8
w=(5*a**3-5*a*a*u-16*a*b-5*a*u*u+16*b*u+16*c+5*u**3)/16
assert s.expand(v-(b+4*a*y+10*y*y))==0
assert s.expand(w-(c+4*b*y+10*a*y*y+20*y**3))==0
m=1+u*t+v*t*t+w*t**3
ff=(1-y*t)*(1+a*t+b*t*t+c*t**3+d*t**4+e*t**5+f*t**6)
assert s.Poly(s.expand(m*(1-y*t)**5-ff),t).rem(s.Poly(t**4,t)).is_zero
print("The equal-cofactor original eighth equations give the exact physical fourth-derivative scalar functional.")

basis=[(s.S.One,s.Rational(1,2))]
for n in range(1,7):
    G=s.Matrix([[s.Rational(1,i+j+2)for i in range(n)]for j in range(n)])
    dd=G.inv()*s.Matrix([-s.Rational(1,n+j+2)for j in range(n)])
    p=x**n+sum(c*x**j for j,c in enumerate(dd))
    assert all(s.integrate(x**(j+1)*p,(x,0,1))==0 for j in range(n))
    h=s.integrate(x*p*p,(x,0,1))
    assert h>0
    basis.append((p,h))
K=s.expand(sum(s.diff(x*p,x,4).subs(x,y)*p/(24*h)for p,h in basis))
f0=91*y**3-117*y**2+45*y-5
assert s.expand(K.subs(x,1)-9240*f0)==0
P,rr=s.div(K,x-1,x)
assert s.Poly(P,x).degree()==5 and s.expand(rr-9240*f0)==0
assert s.Poly(P,x).LC()==s.Poly(K,x).LC()
q=lambda a:arb(str(a))
I=q(1)
def AP(p,v):return arb_poly([q(a)for a in s.Poly(p,v).all_coeffs()[::-1]])
def box(lo,hi):return arb(str((lo+hi)/2),str((hi-lo)/2))
def sg(a):
    if a>0:return 1
    if a<0:return -1
    raise AssertionError(("not strict",a))
def tight(p,lo,hi,target,uniform=False):
    lo,hi=F(lo),F(hi)
    d=sg(p(q(lo)));assert sg(p(q(hi)))==-d
    while hi-lo>target:
        m=(lo+hi)/2;v=p(q(m))
        if 0 in v:
            assert uniform
            break
        if sg(v)==d:lo=m
        else:hi=m
    assert hi-lo<F("1e-64")
    rr=box(lo,hi);sg(p.derivative()(rr))
    return rr
sites=[(".19491",".19492"),(".42062",".42064"),(".67016",".67018")]
bands=[
    [(".09941",".09943"),(".30333",".30335"),(".54985",".54988"),(".77273",".77276"),(".92909",".92912")],
    [(".07934",".07937"),(".26017",".26020"),(".50529",".50533"),(".74893",".74896"),(".92524",".92528")],
    [(".07207",".07210"),(".23273",".23277"),(".45842",".45846"),(".70303",".70307"),(".90298",".90302")],
]
Ys=[tight(AP(f0,y),lo,hi,F("1e-103"))for lo,hi in sites]
assert all(abs(x-y)>q(".1")for i,x in enumerate(Ys)for y in Ys[:i])
j6=list(map(F,("4/429","-24/143","150/143","-40/13","60/13","-24/7","1")))
G6=sum(s.Rational(z.numerator,z.denominator)*x**j for j,z in enumerate(j6))
assert all(s.integrate(x**(k+2)*G6,(x,0,1))==0 for k in range(6))
mm=[sum(j6[j]*comb(j,k)for j in range(k,7))*F((-1)**k,k+1)for k in range(7)]
coef=s.Poly(P,x).all_coeffs()[::-1]
count=0
for number,(y0,bs) in enumerate(zip(Ys,bands),1):
    p=arb_poly([AP(c,y)(y0)for c in coef]);sg(p[5])
    zs=[tight(p,lo,hi,F("1e-85"),True)for lo,hi in bs]
    for i,z in enumerate(zs):
        assert q(".05")<z<q(".95") and abs(z-y0)>q(".025")
        assert all(abs(z-x)>q(".05")for x in zs[:i])
    def res(z,bb):
        ss=I-bb;assert ss>q(".05")
        aa=(I-z)/ss
        assert aa>0 and aa!=I and abs(aa-I)>q(".05")
        l=(7*aa*aa-7*aa+2)/210
        la=aa**5*(2*aa*aa-7*aa+7)/210
        return sum(q(c)*(la-l*aa**(k+1))*ss**k for k,c in enumerate(mm))
    out=[]
    for i,z in enumerate(zs):
        row=[]
        for j,bb in enumerate(zs):
            if i==j:row.append(".");continue
            r=res(z,bb)
            assert abs(r)>q("1e-9")
            row.append("+" if sg(r)>0 else "-")
            count+=1
        out.append("".join(row))
    print(f"Kernel {number}: five real distinct nonendpoint roots; old orientation signs: {' '.join(out)}")
assert count==60
print("All sixty original undivided old-orientation tests fail with strict clearance.")
