"""Universal exact fifth-clock equations plus a relative finite-fibre certificate."""
from pathlib import Path
from hashlib import sha256
import os
import sys
from flint import nmod_poly
from itertools import combinations, permutations
from math import prod

here = Path(__file__).resolve().parent
roots = [Path(r) for r in os.environ.get("RK_M5_INPUT_ROOTS", str(here.parent)).split(os.pathsep)]
row = next(s for s in (here/"PINNED.tsv").read_text().splitlines()
           if "-consecutive-zero-fifth-diagonal-exclusion\t" in s)
name, digest = row.split("\t")
source = next(r/name for r in roots if (r/name/"SHA256SUMS").is_file() and
              sha256((r/name/"SHA256SUMS").read_bytes()).hexdigest()==digest)
sys.path.insert(0, str(source))
from scalar import (x, w, y, u, a0, k, mu, q2, d0, slope, Q, I, E, mul, sn, hull, ip, sc,
                    su, add, quo, cle, ex, sat, mp, zcoef, C, A, W, Z, direct,
                    main_identities, quadratic)
from algebra import primitive, prem, res2, det, leadcoef, reduce

p3,p4,L,D,G,Wf=main_identities()
p5=mul(p4,sn(u)); J5=I(p5); P=p4
alpha=[a0,k]; delta=w*(u-y)/(1+w)
N=w*E(p4,u)-E(L,u)
Earlier=(Q(1),y,u)
Be=(-E(L,1),-E(L,y),N)
chi=ip(Earlier,[-E(J5,s)/b for s,b in zip(Earlier,Be)])
c=sc(mul(sn(1),sn(y)),delta**2*u*(u-x)/N)
K,Kguard=quadratic();K=primitive(K)
guard=Kguard
for r in (q2,d0,N,u,u-1,u-x,u-y,slope):
    guard*=mp(r.a)*mp(r.b)
e=1+mu+w*k
assert not E(add(sn(u+delta),add(sc(alpha,w),sc(hull((0,)),mu))),u)
assert not any(su(add(sn(u+delta),add(sc(alpha,w),sc(hull((0,)),mu))),sc(sn(u),e)))

def prim(P0):
    p,d=cle(P0)
    return primitive(sat(p,guard*d))
def Baffine(f,c):
    if direct:
        # Coefficients after subtracting alpha E3 from E4, in the
        # literal S3=L+B, S4=IP+alpha B basis.
        Z0=add(sn(u+delta),sc(alpha,1+w))
        tryM=su(add(su(mul(Z0,alpha),mul(alpha,sn(y))),c),sc(chi,e))
        tryQ=su(su(mul(Z0,I(P)),mul(mul(alpha,sn(y)),L)),sc(I(p5),e))
        return tryM,tryQ
    return (su(add(f,c),sc(chi,e)),
            su(add(mul(f,L),sc(mul(mul(add(sn(u+delta),sc(alpha,1+w)),hull((0,))),P),mu)),sc(J5,e)))
M,Q0=Baffine(mul(alpha,su(sn(u+delta),D)),c)
assert len(M)==3 and len(Q0)==7
Q3=quo(Q0,hull((0,0,0)))
m,q=prim(M),prim(Q3)
assert m.degrees()==(2,5,14) and q.degrees()==(3,1,3)
assert not (Q3[0]-w*x*x*(x+1)*(x-1)**2/(5*(x-2)*(2*x-1)*q2))

H=su(mul(L,M),Q0)
V=su(mul(J5,M),mul(chi,Q0))
if direct:
    s3=H
    s4=su(mul(I(P),M),mul(alpha,Q0))
    U=su(mul(mul(p5,M),su(mul(sn(y),s3),sc(s4,1+w))),mul(V,su(s3,mul(sc(P,w),M))))
else:
    U=su(mul(mul(p5,M),su(mul(D,H),mul(G,M))),mul(V,su(H,mul(sc(P,w),M))))
U=quo(U,hull((0,0,0,0,1,1,y,y,u,u)))
assert prim(U)==K*K
assert prim(V).gcd(K)==K
assert prim(add(mul(D,J5),mul(chi,Wf))).gcd(K)==K
print("Universal exact fifth clock: the cleared elimination is K2 squared; nonzero epsilon forces M=Q=0.")

Norm=[primitive(sat(res2(p,r,0),guard)) for p,r in ((K,m),(K,q),(m,q))]
assert [tuple(v.degrees()) for v in Norm]==[(0,17,44),(0,13,33),(0,16,40)]
gold=A*A-3*A+1
h=primitive(reduce(lambda a,b:a.gcd(b),Norm))
J=primitive(ex(h,gold))
assert J.degrees()==(0,9,23)
coeffs=[leadcoef(J,1,i) for i in range(J.degrees()[1]+1)]
assert reduce(lambda a,b:a.gcd(b),coeffs).total_degree()==0
print("The three full projections have joint primitive gcd (x^2-3x+1)*J; J bidegree (23,9) has unit coefficient content in omega.")

# Work over the original quadratic field first; removing the shared fifth
# factor at v=y is guarded, even if the physical omega later lowers degrees.
import sympy as s
ax,om,zz=s.symbols("a om V")
Kg=s.QQ.alg_field_from_poly(s.Poly(ax**2-3*ax+1,ax),alias='a')
aa=Kg.unit; ac=[Kg.one,aa]
def spec(f):
    co={}
    for (i,j,k),r in f.to_dict().items():
        i,j,k=map(int,(i,j,k))
        while len(ac)<=k:ac.append(ac[-1]*aa)
        co[(i,j)]=co.get((i,j),Kg.zero)+int(r)*ac[k]
    return s.Poly.from_dict(co,(zz,om),domain=Kg)
Y=spec(cle(sn(y))[0])
Ks,Ms,Qs=[spec(p).exquo(Y) for p in (K,m,q)]
assert [(p.degree(zz),p.degree(om)) for p in (Ks,Ms,Qs)]==[(1,2),(1,3),(2,1)]
if direct:
    def fres(p,r):
        da,db=p.degree(zz),r.degree(zz)
        assert da==1
        ff=s.Poly(p.as_expr(),zz,domain=Kg.poly_ring(om))
        gg=s.Poly(r.as_expr(),zz,domain=Kg.poly_ring(om))
        a,b=ff.nth(1),ff.nth(0)
        return s.Poly(sum(gg.nth(j)*(-b)**j*a**(db-j) for j in range(db+1)),om,domain=Kg)
else:
    def fres(p,r):return p.resultant(r).as_poly(om)
expected=[4,3,5]
kgates=[fres(a,b) for a,b in ((Ks,Ms),(Ks,Qs),(Ms,Qs))]
assert [f.degree() for f in kgates]==expected
d=reduce(s.gcd,kgates).monic()
wa,wb=(5-2*aa)/3,(2-5*aa)/3
assert d==s.Poly.from_dict({(3,):Kg.one,(2,):-(wa+wb),(1,):wa*wb},om,domain=Kg)
for ww in (wa,wb):
    polys=[f.eval(om,Kg.to_sympy(ww)).as_poly(zz) for f in (Ks,Ms,Qs)]
    fg=reduce(s.gcd,polys).monic()
    vv=(aa+1) if ww==wa else (8*aa-4)/5
    assert fg==s.Poly.from_dict({(1,):Kg.one,(0,):-vv},zz,domain=Kg)
    if ww==wa:
        assert not spec(cle(sn(y))[0]).eval(om,Kg.to_sympy(ww)).as_poly(zz).eval(Kg.to_sympy(vv))
        continue
    def EV(poly):
        n,d=cle(poly)
        def ev0(f):return sum((c*vv**i*ww**j for (i,j),c in spec(f).rep.to_dict().items()),Kg.zero)
        return ev0(n)/ev0(d)
    vs=(Kg.one,EV([y]),EV([u]),vv)
    bv=EV(D)*EV(p5)/EV(chi)+ww*EV(p4)-EV(L)
    assert bv==(232*aa-88)/1875
    fs=[EV([t]) for t in Be]+[bv]
    dz=[]
    for n in range(6):
        vals=[b**(n+1)/c for b,c in zip(vs,fs)]
        if direct:
            for j in range(1,4):
                vals=[(vals[i+1]-vals[i])/(vs[i+j]-vs[i]) for i in range(len(vals)-1)]
            dz.append(vals[0])
        else:
            dz.append(sum((vals[i]/prod((t-b for j,b in enumerate(vs) if i!=j),start=Kg.one)
                           for i,t in enumerate(vs)),Kg.zero))
    fit=[(dz[k-1],k*dz[k-1],k*k*dz[k-1],-k*dz[k-2],-k*k*dz[k-2]) for k in range(2,7)]
    zdet=sum(((-1)**sum(js[i]>js[j] for i in range(5) for j in range(i+1,5))*
             prod((fit[i][js[i]] for i in range(5)),start=Kg.one) for js in permutations(range(5))),Kg.zero)
    assert zdet==10386693668160000-3955482642240000*aa and zdet
print("The golden quadratic is excluded: after the forbidden omega=0 or v=y, its original-field moment determinant is nonzero.")

# Relative norm witness, not a modular assumption about the actual tableau.
# It proves simultaneous nonvanishing over Q(x) for the norm factors below.
p,xa=101,3
def spp(f):
    out=[0]*max(1,f.degrees()[1]+1)
    for (i,j,k),r in f.to_dict().items():
        assert not i
        out[j]=(out[j]+int(r)*pow(xa,int(k),p))%p
    return nmod_poly(out,p)
mod=spp(J)
assert mod.degree()==9 and mod.gcd(mod.derivative()).degree()==0
assert list(map(int,mod.coeffs()))==[12,66,46,33,20,36,17,79,43,33]
def inv(c):
    h,q,_=(c%mod).xgcd(mod)
    assert h==nmod_poly([1],p)
    return q%mod
Z0,Z1=nmod_poly([],p),nmod_poly([1],p)
k2=zcoef(K,2)
assert inv(spp(k2))
R=primitive(sat(prem(m,K),guard))
assert R.degrees()==(1,9,24)
r0,r1=[zcoef(R,i) for i in (0,1)]
assert inv(spp(guard))
V0=(-spp(r0)*inv(spp(r1)))%mod
def at(f):
    vs={}
    for (i,j,k),r in f.to_dict().items():
        if i not in vs:vs[i]=[0]*(f.degrees()[1]+1)
        vs[i][j]=(vs[i][j]+int(r)*pow(xa,int(k),p))%p
    h=Z0
    for i in range(max(vs,default=0),-1,-1):
        h=(h*V0+nmod_poly(vs.get(i,[]),p))%mod
    return h
assert not at(K) and not at(q) and not at(m)
def qv(a):return (spp(mp(a.a))*inv(spp(mp(a.b))))%mod
def ev(f):
    n,d=cle(f)
    return at(n)*inv(at(d))%mod
v=V0; yy,uu=qv(y),qv(u)
C0=ev(chi);D0=ev(D)
P_B=su(mul(D,p5),mul(chi,su(L,sc(p4,w))))
Bv=ev(P_B)*inv(C0)%mod
assert inv(Bv) and inv(D0)
for s0 in (Z0,Z1,nmod_poly([xa],p),yy,uu):
    assert inv(v-s0)
ns=(Z1,yy,uu,v)
bs=tuple(map(qv,Be))+(Bv,)
def earlier(n):
    vals=[pow(s0,n+1,mod)*inv(b) % mod for s0,b in zip(ns,bs)]
    if direct:
        for j in range(1,4):
            vals=[(vals[i+1]-vals[i])*inv(ns[i+j]-ns[i])%mod for i in range(len(vals)-1)]
        return vals[0]
    return sum((vs*inv(prod((s0-t for j,t in enumerate(ns) if i!=j),start=Z1))
                            for i,(s0,vs) in enumerate(zip(ns,vals))),Z0)%mod
ds=[earlier(n) for n in range(6)]
MM=[(ds[k-1],k*ds[k-1],k*k*ds[k-1],-k*ds[k-2],-k*k*ds[k-2]) for k in range(2,7)]
if direct:
    Rdet=sum(((-1)**sum(js[i]>js[j] for i in range(5) for j in range(i+1,5))*
            prod((MM[i][js[i]] for i in range(5)),start=Z1) for js in permutations(range(5))),Z0)%mod
else:
    d=ds
    # Coefficient-expanded determinant, conformance check independent of the literal expansion.
    Rdet=(12*(d[0]*d[1]*d[3]*d[4]*d[5]-8*d[0]*d[2]**2*d[4]*d[5]+15*d[0]*d[2]*d[3]**2*d[5]
       -8*d[0]*d[2]*d[3]*d[4]**2+12*d[1]**2*d[2]*d[4]*d[5]-40*d[1]**2*d[3]**2*d[5]
       +27*d[1]**2*d[3]*d[4]**2+20*d[1]*d[2]**2*d[3]*d[5]-24*d[1]*d[2]**2*d[4]**2
       +5*d[1]*d[2]*d[3]**2*d[4]))%mod
assert list(map(int,Rdet.coeffs()))==[58,68,87,71,99,72,2,2,47]
assert inv(Rdet)*Rdet%mod==Z1
print("Relative norm witness x=3 modulo 101: full degree nine, all denominators are units, and the original 5-by-5 determinant is a unit.")
print("Finitely many actual prior scalar histories; no existence, global branch exclusion, or width improvement claimed.")
