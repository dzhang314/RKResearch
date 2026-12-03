"""Exact rational G bracket and outward true cubic remainder, affine and clock guards."""
from fractions import Fraction as F
from flint import arb, ctx, fmpq
ctx.prec=850
def a(v):
    t=F(v);return arb(fmpq(t.numerator,t.denominator))
O=a(1);Z=a(0)
def val(p,x):
    t=x*0
    for y in reversed(p):t=x*t+y
    return t
def add(p,q):
    z=p[0]*0
    return [(p[i]if i<len(p)else z)+(q[i]if i<len(q)else z)for i in range(max(len(p),len(q)))]
def sc(p,c):return [c*x for x in p]
def mul(p,q):
    v=[p[0]*0]*(len(p)+len(q)-1)
    for i,x in enumerate(p):
        for j,y in enumerate(q):v[i+j]+=x*y
    return v
def nz(v):
    assert 0 not in v,v
    return v
def zr(v):
    assert 0 in v and v.rad()<a("1e-57"),v
def roots(f,lo,hi,d,n=290):
    u,v=F(lo),F(hi)
    s,b=f(a(u)),f(a(v))
    assert s*b<0,(s,b,u,v)
    for _ in range(n):
        m=(u+v)/2;e=f(a(m))
        if 0 in e:break
        if e*s>0:u=m
        else:v=m
    out=a(u).union(a(v));nz(d(out));return out
R=a("3/5");al=(R-a("5/2"))/20;be=O/4;cc=-O/20
j=[a(v)for v in ("1/132","-5/33","10/11","-25/11","5/2","-1")]
P=[-384*R**3+1480*R*R-1450*R+375,-25600*R*R+80800*R-52000,2560000-1152000*R,-57600000*O,506880000*O]
p1=[i*v for i,v in enumerate(P)if i]
G=roots(lambda x:val(P,x),".05797454",".05797455",lambda x:val(p1,x),390)
nz(G);amp=nz((G+R*al)/cc)
k=lambda i:R*(O/(i+2)-be)+al
ll=lambda i:be-O/(i+2)
u0=cc*j[0]/G;u1=(cc*j[1]-k(0)*u0)/G;u2=(cc*j[2]-k(1)*u1-ll(0)*u0)/G
W=sc([u0,u1,u2,O],amp)
D=[Z]+[v/(i+2)for i,v in enumerate(W)]
Q=sc(add(D,sc(mul([al,be],W),-O)),1/(amp*cc))
for v in add(add(mul([R,-O],Q),W),sc(j,-O)):zr(v)
qr=[]
for lo,hi in (("-.0057","-.0056"),(".4583",".4585"),(".7324",".7325"),(".9147",".9149")):
    q=roots(lambda x:val(Q,1-x),lo,hi,lambda x:-val([i*v for i,v in enumerate(Q)if i],1-x))
    qr.append(q);nz(val(W,1-q))
assert Q[-1].contains(1)
print("original degree-four triangular remesh, G",G.str(20),"cubic remainder amplitude",amp.str(20))
print("four real simple Q4 roots and W nonzero at each:",*[v.str(16)for v in qr])
print("cubic true affine moment paid with nonzero Q4-multiple",nz(amp*cc).str(20))
