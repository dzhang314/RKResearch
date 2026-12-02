#!/usr/bin/env python3
from contextlib import redirect_stdout
from hashlib import sha256
from io import StringIO
from pathlib import Path
from types import FunctionType
import runpy
from flint import arb_poly

R=Path(__file__).resolve().parents[1]
D0=R/"dirk14-diffuse-d2-direct-signed-degree-five-quadratic-seventh-scale"
M0=D0/"SHA256SUMS"
assert sha256(M0.read_bytes()).hexdigest()=="4ae1fb67aef292b11346844c26cf4f7e325d174226f5314d33968f43d045ec79"
for line in M0.read_text().splitlines():
    h0,f0=line.split(maxsplit=1)
    assert sha256((D0/f0).read_bytes()).hexdigest()==h0
with redirect_stdout(StringIO()) as cap:
    P=runpy.run_path(str(D0/"replay.py"))
assert cap.getvalue()==(D0/"expected.txt").read_text()
lin_seven,scale_poly,adapt_Q4,H,S=(P[n0]for n0 in ("lin_seven","scale_poly","adapt_Q4","H","S"))
V=P["P"]
for n0 in ("B","Q","I","Z","X","t6","exact","eq","nz","row","pp","pd","pe","psub","hull","der","dot","int0",
           "jacs","norms","W","root","monic_div","old0"):
    globals()[n0]=V[n0]

# Isolated true seventh in the old divided-pivot-zero case.
tt=exact("5/2")
info=lin_seven(t6,tt)
c0,c1,c2=info["E"]
DD=c1*c1-4*c0*c2
assert DD>0
d=(-c1-DD.sqrt())/(2*nz(c2))
assert B("1.5510")<d<B("1.5512")
eq(pe(info["E"],d));nz(info["A"]);nz(info["V"])
pv=pe(info["Delta"],d)
assert B("-5650")<pv<B("-5649")
s,q=pe(info["S"],d)/pv,pe(info["Q"],d)/pv
assert B("-.25149")<q<B("-.25147")
eq(I+s*tt)
lam=lambda y:I+s*y+q*y*y
g7=nz(pe(info["z"],d))/nz(pe(info["l"],d))
assert B("-.52392")<g7<B("-.52391")
eq(lam(tt)-q*tt**2);nz(lam(tt))
ys,gs,rows=info["ys"],info["gs"],info["rows"][:]
L5=info["L5"];F6=info["F6"]
ll=[I,s,q]
P=[pp(ll,v)for v in info["ps"][:5]]+[pd(pp(ll,info["ps"][5]),L5)[1]]
Qp=[pp(ll,H),pp(ll,S),pd(pp(ll,info["Q2"]),L5)[1]]
ra=lambda t:[pe(p,t)/nz(lam(t))for p in P]
sva=lambda t,g:[t**(j+1)/(j+1)+g*x for j,x in enumerate(ra(t))]
ma=lambda t:[pe(u,t)/nz(lam(t))for u in Qp]
rows.append(row([z-d*tt**j for j,z in enumerate(sva(tt,g7))],ys)+[d])
yy=[*ys,tt];gg=[*gs,g7]
# The exact positive interior scalar attachment pays the same proper heights.
((l,h),mul)=W["ints"][1]
ss=W["B"](l).union(W["B"](h));dd=W["P"](W["di"])(ss).sqrt()
a,b=(ss-dd)/2,(ss+dd)/2
T0=scale_poly(info,tt,adapt_Q4(a,b))
Pe=arb_poly([pe(p,d)for p in T0])
assert Pe.degree()==4;nz(Pe[4])
e0=root(Pe,".05962",".05965",Q("1e-38"))
eq(Pe(e0));nz(Pe.derivative()(e0))
zs=[e0*y for y in yy[1:]]
H0=arb_poly(hull(zs));dh=der(hull(yy[1:]))
jacp=list(map(arb_poly,jacs))
U0=arb_poly([Z])
for j in range(6):
    c=-sum(y*lam(y)*jacp[j](e0*y)/(g*nz(pe(dh,y)))for y,g in zip(yy[1:],gg[1:]))/(e0**4*norms[j])
    U0+=c*jacp[j]
C0=-U0(b)/nz(jacp[6](b));nz(C0)
V0=U0+C0*jacp[6]
eq(V0(a));eq(V0(b))
R0,rr=monic_div(V0*(1/C0),(X-a)*(X-b))
for v in rr:eq(v)
Xex=[root(R0,l,r,Q("1e-29"))for l,r in ((".2158",".2161"),(".4016",".4020"),(".7976",".7980"),(".9363",".9367"))]
XX=[Z,*zs,I,b,a,*Xex]
assert len(XX)==14
assert all(0<x<1 for i,x in enumerate(XX)if i not in (0,7))
for i,x in enumerate(XX):
    nz(lam(x/e0))
    for y in XX[:i]:assert abs(x-y)>B(".0037")
OM=arb_poly(hull(XX))
for v in (OM-X*(X-1)*H0*V0*(1/C0)).coeffs():eq(v)
Iv=[nz(pe(int0(hull(XX[:i]+XX[i+1:])),I))for i in range(14)]
ww=[u/nz(OM.derivative()(x))for x,u in zip(XX,Iv)]
assert all(abs(u)>B(".00088")for u in ww)
height=[Z if i in (0,7,8)else nz(x*lam(x/e0)/(C0*u))for i,(x,u) in enumerate(zip(XX,Iv))]
for a0,b0 in zip(height,gg):eq(a0-b0)
for i in (*range(1,7),*range(9,14)):eq(Iv[i]*height[i]-XX[i]*lam(XX[i]/e0)/C0)
for j in range(14):eq(dot(ww,[x**j for x in XX])-I/(j+1))
err=nz(dot(ww,[x**14 for x in XX])-I/15)
r6=psub([0,0,0,0,0,0,1],F6)[:6]
for i,row0 in enumerate(rows):
    assert len(row0)==i+1
    raw=[e0*ww[i]*v/nz(ww[j])for j,v in enumerate(row0)]+[Z]*(6-i)
    assert all(u==0 for u in raw[i+1:])
    read=lambda f:dot(raw,[ww[k]*f(y,height[k])for k,y in enumerate(yy)])/(e0*ww[i])
    t,gi=yy[i],height[i]
    for j,tar in enumerate(sva(t,gi)):eq(read(lambda y,g:y**j)-tar)
    tar=pe(int0(r6),t)+gi*dot(r6,ra(t))+sum(row0[j]*pe(F6,yy[j])for j in range(6,len(row0)))
    eq(read(lambda y,g:y**6)-tar)
    for j,tar in enumerate(ma(t)):eq(read(lambda y,g:y**j*g)-gi*tar)
def oldr(p,l,r,n):
    assert (l,r)==("1.54","1.555")
    return root(p,"1.4851","1.4855",Q("1e-31"))
oldP=FunctionType(old0.__code__,{**old0.__globals__,"root":oldr})
assert B("1.4851")<oldP((I-a)/(I-b),I-b,[*XX[1:7],*Xex])<B("1.4855")

assert B("5.666e-9")<err<B("5.668e-9")
print("The old auxiliary cofactor divisor vanishes at a genuinely regular seventh with live actual quadratic λ and height.")
print("The positive interior scalar attachment has fourteen distinct sites in [0,1], fourteen moments and eleven cofactor identities.")
print("Seventy original signed reverse comparisons and all original old and restore-denominator checks pass. Strict scalar size-fifteen failure.")
print("No eighth or ordinary-order claim.")
