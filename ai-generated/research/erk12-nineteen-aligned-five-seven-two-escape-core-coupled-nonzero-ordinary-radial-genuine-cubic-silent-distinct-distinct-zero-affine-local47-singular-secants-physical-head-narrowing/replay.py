from pathlib import Path
from hashlib import sha256
from json import loads
from flint import fmpq_poly,fmpz_mod_poly_ctx
from math import comb
from contextlib import redirect_stdout
from io import StringIO
base=Path(__file__).resolve().parent.parent
pp=base/"erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-late-product-pencil-discs"/'replay.py'
pins=loads("[[\"erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-late-product-pencil-discs\",\"c0efb8d720a604cf49a1dcf1b96b81615e2ba47f6b2b40b3b1cc639b7b2ffeee\"],[\"erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-exact-resultant-degree\",\"9b09487d7e7e4683298b17b8a44e0c3952873fa3407001dc5c9cf2006e86933b\"],[\"erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-generic-finite-scales\",\"7452359a978a0ffa796766fa828603f42c67e7065e08f25fd7b9268b2109e5d9\"]]")
for a,b in pins:
    assert sha256((base/a/'SHA256SUMS').read_bytes()).hexdigest()==b,a
G={'__file__':str(pp)}
with redirect_stdout(StringIO()):
 exec(compile(pp.read_text().split('\nfrom flint import fmpz_poly,fmpq_poly',1)[0],str(pp),'exec'),G)
F,M=G['F'],G['Ms']
S=G['z']
t=fmpq_poly([0,1])
q=528*t**4-528*t**3+180*t*t-24*t+1
q=q/q.leading_coefficient()
def R(a):
    return (a if type(a)==fmpq_poly else fmpq_poly([a]))%q
def Z(a):
    a=R(a)
    d,u,v=a.xgcd(q)
    assert d==1 and R(u*a)==1
    return R(u)
def D5(z):
    return R(132*z**5-330*z**4+300*z**3-120*z*z+20*z-1)
A,B=D5(2*t),D5(t)
a0=R((11*A-16*B)/4)
h1=R(3-40*t)
h2=R(-2*(4752*t**5-5280*t**4+1800*t**3-240*t*t+1)-2*a0)
h3=R(-528*t**5+a0)
qa=h3; qb=R(h2+2*qa); qc=R(h1+2*qb)
assert R(2+2*qc)==0
inv=Z(qa)
p1,p0=R(qb*inv),R(qc*inv)
def res(a):
    v=a(33)
    p=47
    return int(v.numerator)*pow(int(v.denominator)%p,-1,p)%p
def val(P,r):
    return (res(P[0])+r*res(P[1]))%47
dqua=(int(q(33).numerator)%47,res(q.derivative()),res(p1),res(p0),res(qa))
print('quartic center simple branch, monic actual auxiliary r quadratic data',dqua,flush=True)
assert dqua[0]==0 and dqua[1]!=0
assert all((r*r+dqua[2]*r+dqua[3])%47==0 and (2*r+dqua[2])%47!=0 for r in (8,39))
def ev(p,it=0,ir=0):
    deg=max(j-ir for i,j in p if i>=it and j>=ir)
    cols=[{}for j in range(deg+1)]
    for (i,j),c in p.items():
        if i>=it and j>=ir:cols[j-ir][i-it]=c*comb(i,it)*comb(j,ir)
    a,b=R(0),R(0)
    for row in reversed(cols):
        rr=R(fmpq_poly([row.get(i,0)for i in range(max(row.keys(),default=-1)+1)]))
        a,b=R(rr-b*p0),R(a-b*p1)
    return (a,b)
e=[ev(F)]+[ev(q0)for q0 in M]
zero=[not bool(a) and not bool(b) for a,b in e]
print('exact F and each M entry vanish at the auxiliary algebra',zero,flush=True)

assert all(zero)
p=47;P=fmpz_mod_poly_ctx(p);U=P.gen()
rank=G['rank'];mins=G['mins'];resh=G['reshape']

fjets=[ev(F,k-j,j)for k in (1,2)for j in range(k+1)]
mjets=[ev(a,i,1-i)for i in (1,0)for a in M]
assert all(not bool(a) and not bool(b) for a,b in fjets+mjets)
print('first M jets and first/second F jets vanish exactly in the auxiliary algebra')
mquad=[[ev(a,2-j,j)for a in M]for j in range(3)]
assert all(bool(a) or bool(b) for rr in mquad for a,b in rr)
for r,roots in ((8,(41,11)),(39,(2,3))):
    rr=[[val(c,r)for c in row]for row in mquad]
    g=P(0)
    Rmat=resh([sum((v*U**j for j,v in enumerate(col)),P(0))for col in zip(*rr)])
    for f in mins(Rmat,3):g=g.gcd(f)
    assert g==(U-roots[0])**3*(U-roots[1])**3
    assert rank(resh(rr[2]),p)==3 and rank(resh(rr[0]),p)==3
    print('finite slope gcd and horizontal/vertical ranks',r,g,3,3)

def m(a):return a%47
def div(a,b):return m(a*pow(m(b),-1,47))
def h0(t,r):
    return m(2+(3-40*t)*r-2*(4752*t**5-5280*t**4+1800*t**3-240*t*t+1)*r*r-528*t**5*r**3)
def d5(z):return m(132*z**5-330*z**4+300*z**3-120*z*z+20*z-1)
def d5p(z):return m(660*z**4-1320*z**3+900*z*z-240*z+20)
def be(t,r):
    A,B,Ap,Bp=d5(2*t),d5(t),m(2*d5p(2*t)),d5p(t)
    f=m(r*r*(2-r));fr=m(4*r-3*r*r)
    H=h0(t,r);kap=div(H,3*A*f)
    j0=m(4752*t**5-5280*t**4+1800*t**3-240*t*t+1)
    j1=m(23760*t**4-21120*t**3+5400*t*t-480*t)
    Hr=m(3-40*t-4*j0*r-1584*t**5*r*r)
    Ht=m(-40*r-2*j1*r*r-2640*t**4*r**3)
    Dt=m(div(16*Bp,A)-div(16*B*Ap,A*A)+div(4*Ht,A*f)-div(12*kap*Ap,A))
    Dr=div(4*(Hr*f-H*fr),A*f*f)
    Dx=m(-3+12*kap)
    D2=m(-6+div(16*B-5*A,A)+12*kap)
    Q2=m(-528*t**5+3*A*kap)
    Q1=m(-2*j0-6*A*kap+r*Q2)
    Q0=m(3-40*t+r*Q1)
    e,j,a=div(-Q1,Q2),div(Q0,Q2),div(4*Q2,A)
    xi,gamma=div(e-2,j),m(20-8*e+3*j)
    n=m(D2+div(a*gamma*(xi*r-1),4))
    assert xi==24 and D2==0 and n==42
    # Work in the exact reciprocal chart; the original l is not reduced.
    pi=m(2*r)
    assert m(pi-j)==m(2*pi)
    dy=div(pi*n,a*r*(2-xi*pi))
    dx=div(j*n,a*r*(4-e))
    assert m(dy+div(gamma,4))==0
    qprime=m(2112*t**3-1584*t*t+360*t-24)
    sig=div(320*r*t*qprime,j*n*A*(2-r))
    h0c=m(div(Dt,sig)+Dx*dy);h1c=div(Dr,sig)
    coef=m(4*dy*a*(2-r))
    bad=div(-h0c,h1c)
    return (dx,dy,sig,Dt,Dr,h0c,h1c,coef,bad)
for r,roots,want,heads in (
     (8,(41,11),(44,42,29,39,4,43,5,7,29),(15,37)),
     (39,(2,3),(5,3,39,17,43,26,24,7,42),(2,37)),
):
    Q=be(33,r)
    assert Q==want and Q[-1] not in roots
    near=tuple(div(Q[-2],Q[-4]+Q[-3]*z)for z in roots)
    W=tuple(div(-v-4,3)for v in near)
    assert near==heads
    print('physical scale slopes; scaled harmonic/late shifts, sigma factor, D derivatives, D(y)/sigma and pole slope',r,Q)
    print('old paid near-2 heads and drivers in the two finite slope directions',r,near,W)
print('necessary narrowing only; neither rational residue disc is excluded')
