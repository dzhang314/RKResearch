#!/usr/bin/env python3
from pathlib import Path
from hashlib import sha256
from functools import cache
from itertools import product, combinations_with_replacement
from math import prod as iprod
import json
import sys
import sympy as S

rdir=Path(sys.argv[1]) if len(sys.argv)==2 else Path(__file__).resolve().parents[1]
old_base = rdir / "dirk13-two-free-copy-eight-bank"
old_manifest = (old_base / "SHA256SUMS").read_bytes()
assert sha256(old_manifest).hexdigest() == "c1af631fc070c8e10242c6934f521d24bc098f97835e4e963e856ff2746069fb"
for line in old_manifest.decode().splitlines():
    digest, name = line.split(maxsplit=1)
    assert sha256((old_base / name).read_bytes()).hexdigest() == digest
old_data = json.loads((old_base / "generic-eight.json").read_text())
q=S.Rational
ratio, scale = q(2), q(1,3)
def get(pair):
    num, den = [sum(q(a)*ratio**j for j,a in enumerate(p)) for p in pair]
    assert den != 0
    return num/den
old_A = scale*S.Matrix([[get(e) for e in row] for row in old_data["A"]])
old_D = S.Matrix([[get(e)/scale**i for e in row] for i,row in enumerate(old_data["D"])])
clock = [scale*get(e) for e in old_data["c"]]
assert all(old_A[i,j] == 0 for i in range(8) for j in range(i+1,8))
assert old_A*S.ones(8,1) == S.Matrix(clock)
for i in (0,5,7):
    assert S.Matrix([[clock[i]**j for j in range(6)]])*old_D == S.eye(8)[i,:]
    assert S.Matrix([[clock[i]**(j+1)/(j+1) for j in range(6)]])*old_D == old_A[i,:]
c = S.Symbol("c")
B_c = S.Poly(c*(c-scale)*(c-scale*ratio),c,domain=S.QQ)
sigma_c = (B_c**2).diff()
@cache
def parts(n,k=1):
    if not n: return [()]
    return [(j,*p) for j in range(k,n+1) for p in parts(n-j,j)]
lists=[[] for _ in range(8)]
bands=[]
six_live=False
counts=[]
for m in range(1,8):
    for pat in parts(m-1):
        for ps in product(*[combinations_with_replacement(lists[k],pat.count(k)) for k in sorted(set(pat))]):
            kids=[j for cc in ps for j in cc]
            den=m*iprod(d for d,a in kids)
            f=S.Matrix([iprod(a[i] for d,a in kids) for i in range(8)])
            pure=q(m,den)
            assert all(f[i]==pure*clock[i]**(m-1) for i in (0,5,7))
            decoded = S.Poly(sum(e*c**j for j,e in enumerate(old_D*f)),c,domain=S.QQ)
            residual = S.Poly(pure*c**(m-1),c,domain=S.QQ)-decoded
            if m<=5: assert residual.is_zero
            if m==6:
                co=residual.exquo(sigma_c)
                assert co.degree()<=0
                six_live = six_live or not co.is_zero
            if m==7:
                co=residual.exquo(B_c)
                bands.append([co.nth(j) for j in range(4)])
            lists[m].append((den,old_A*f))
    counts.append(len(lists[m]))
assert counts == [1,1,2,4,9,20,48]
assert six_live and S.Matrix(bands).rank()==4
print("The literal rational eight-old bank: all 85 rooted profiles, both copy identities, and exact old U rank four.")

r,u,v=q(3,2),q(1,2),q(15,11)
s=q(1,10); X,Y=S.symbols("X Y")
x=[q(0),s,s*r,s*u,s*v,*[q(i,17) for i in range(1,8)]]
olds=[1-clock[i] for i in (0,5,7)]
assert olds==[q(1),q(2,3),q(1,3)]
scalar_sites=[t for j,t in enumerate(x) if j!=3]+olds
assert len(scalar_sites)==14 and len(set(scalar_sites+[x[3]]))==15
by=lambda f:S.Poly(f,X,domain=S.QQ)
prod=lambda a:S.prod(a)
BM=by(prod(X-h for h in olds))
L=by(prod(X-h for h in x[1:]))
Omega=by(prod(X-h for h in scalar_sites))
def integ(p):
    pol=p.integrate()
    return pol.eval(1)-pol.eval(0)
masses={a:integ(Omega.exquo(by(X-a)))/Omega.diff().eval(a) for a in scalar_sites}
assert all(masses.values())
assert all(sum(masses[a]*a**j for a in scalar_sites)==q(1,j+1) for j in range(14))
assert sum(masses[a]*a**14 for a in scalar_sites)!=q(1,15)
w=S.Matrix([masses.get(t,0)for t in x])
print("Exact physical signed scalar attachment: 14 live distinct sites, one erased proper new site, moments 0 through 13.")

Yv=[a/s for a in x]
yp=lambda p,y:S.sympify(p).subs(Y,y)
J=lambda p:S.Poly(p,Y).integrate().as_expr()
F3=Y*(Y-1)*(Y-r)
h0=q(1,6)
hr=r**3*(r-2)*(u-1)/(6*(r-u)*(2*r-1))
A1=(r**3/6-hr)/(r-1)
Ar=(r**3/3-r*r/2+hr)/(r*(r-1))
rr=[r-A1-Ar,A1,Ar]
D3=S.interpolate([(1,q(3,2)),(r,(A1+Ar*r**3-r**4/4)/hr)],Y)
M0=S.interpolate([(1,q(1,2)),(r,A1/(6*hr)+Ar)],Y)
assert yp(D3,u)==1+r
D4=S.interpolate([(1,q(9,5)),(r,(A1+Ar*r**4-r**5/5)/hr),(u,1+r+r*r)],Y)
su0,su1,sur=1/r,-1/(r-1),1/(r*(r-1))
du=yp(M0,u)-su1*h0-sur*hr
M1=S.interpolate([(1,q(1,2)),(r,A1/(6*hr)+r*Ar),(u,su1*h0+r*sur*hr+u*du)],Y)
F4=F3*(Y-v)
def S4(f):
    p=S.Poly(f,Y)
    return p.nth(2)+D3*p.nth(3)+D4*p.nth(4)
gv=-yp(J(F4),v)/yp(S4(F4),v)
assert gv!=0 and (r*r-4*r+1)*v+r*(r+1)==0
lam=by(S.interpolate([(x[i],w[i]*g*BM.eval(x[i])*L.diff().eval(x[i]))for i,g in ((1,h0),(2,hr),(4,gv))],X))
assert lam.degree()==2
G=S.Matrix([0,*[lam.eval(a)/(BM.eval(a)*L.diff().eval(a))for a in x[1:]]])
assert all(G[1:]) and w[3]==0 and G[3]!=0
Bvals=[BM.eval(a)for a in x]
assert all(sum(Bvals[i]*G[i]*Yv[i]**j for i in range(12))==0 for j in range(8))

M=S.zeros(5,12)
M[1,0],M[1,1]=w[1]/(2*w[0]),q(1,2)
for j in range(3): M[2,j]=w[2]*rr[j]/w[j]
for j,tap in enumerate([su0,su1,sur]):M[3,j]=G[3]*tap/w[j]
M[3,3]=du
n=[0,1,2,4]
mat=S.Matrix([[Yv[j]**k for j in n]for k in range(4)])
rv=mat.inv()*S.Matrix([v,v*v/2,v**3/3+gv,v**4/4+gv*yp(D3,v)])
for j,a in zip(n,rv):M[4,j]=w[4]*a/w[j]
M[4,3]=(G[4]*yp(M0,v)-(M*G)[4])/G[3]
assert M[4,3]!=0
Yd=S.diag(*Yv)
D5column=M*(Yd**5*w)-S.Matrix([w[i]*Yv[i]**6/6 for i in range(5)])
D5=S.interpolate([(Yv[i],D5column[i]/G[i])for i in range(1,5)],Y)
M2=S.interpolate([(Yv[i],(M*(Yd**2*G))[i]/G[i])for i in range(1,5)],Y)
assert S.degree(D3,Y)<=1 and S.degree(D4,Y)<=2 and S.degree(D5,Y)<=3
assert S.degree(M0,Y)<=1 and S.degree(M1,Y)<=2 and S.degree(M2,Y)<=3
assert all(M[i,j]==0 for i in range(5)for j in range(i+1,12))
gs=[0,0,1,D3,D4,D5]; ms=[M0,M1,M2]
for j,d in enumerate(gs):
    assert M*(Yd**j*w)==S.Matrix([w[i]*Yv[i]**(j+1)/q(j+1)+G[i]*yp(d,Yv[i]) for i in range(5)])
for j,d in enumerate(ms):
    assert M*(Yd**j*G)==S.Matrix([G[i]*yp(d,Yv[i])for i in range(5)])
assert M.row(3)!=S.zeros(1,12)
print("Five actual reverse transpose rows: 45 raw low reads, erased g axis live and used by the next row.")

# The actual early high outputs admit the complete necessary BP3 moments as targets.
rawD6=M*(Yd**6*w)-S.Matrix([w[i]*Yv[i]**7/7 for i in range(5)])
rawK3=M*(Yd**3*G)
for low in (rawD6,rawK3):
    assert low[0]==0
    nom=by(S.interpolate([(x[i],low[i]*Bvals[i]*L.diff().eval(x[i]))for i in range(1,5)],X))
    assert nom.degree()<=3
    out=[0,*[nom.eval(a)/(BM.eval(a)*L.diff().eval(a))for a in x[1:]]]
    assert out[:5]==list(low)
    assert all(sum(out[i]*Bvals[i]*x[i]**j for i in range(12))==0 for j in range(4))
pre=S.Matrix.hstack(*[Yd**i*w for i in range(7)],*[Yd**i*G for i in range(4)])[:11,:]
assert pre.det()!=0
sgm=-2*BM*BM.diff()
assert sgm.eval(x[-1])!=0
print("Both high actual prefix outputs extend to BP3-annihilating targets; preanchor rank 11 and restoration pivot nonzero.")
print("Chosen center: r=%s u=%s v=%s, g_r=%s g_v=%s, live diffuse directions at %d proper labels."%(r,u,v,hr,gv,len(G[1:])))
