"""Exact free-fifth formal-repeat tests. No numerical RK coefficient is used."""
import os
import sys
from pathlib import Path
from itertools import combinations, permutations
from math import gcd, prod
from functools import reduce
from hashlib import sha256
from flint import fmpz_poly, fmpq_poly

# Import just the pinned sparse arithmetic, not any zero-fifth theorem or check.
here = Path(__file__).resolve().parent
roots = [Path(r) for r in os.environ.get("RK_M5_INPUT_ROOTS", str(here.parent)).split(os.pathsep)]
row = next(s for s in (here/"PINNED.tsv").read_text().splitlines()
           if "-consecutive-zero-fifth-diagonal-exclusion\t" in s)
name, digest = row.split("\t")
source = next(r/name for r in roots if (r/name/"SHA256SUMS").is_file() and
              sha256((r/name/"SHA256SUMS").read_bytes()).hexdigest()==digest)
sys.path.insert(0, str(source))
from scalar import (Q, x, y, u, w, xx, ww, q2, d0, slope, a0, k, direct,
                    hull, I, E, ip, mul, add, su, sc, sn, quo, cle, C, A, W, Z,
                    mp, sat, ex, wu, zcoef)

zero, one = C.constant(0), C.constant(1)
nodes = (Q(1), y, u)
p3 = hull((0,1,x))
p4 = mul(p3, sn(y))
p5 = mul(p4, sn(u))
L = I(p3)
N = w*E(p4,u)-E(L,u)
bs = (-E(L,1), -E(L,y), N)

def primitive(f):
    cs=f.to_dict()
    a=reduce(gcd,(abs(int(c)) for c in cs.values()))
    return ex(f, C.constant(a if cs[max(cs)]>0 else -a))

def basic():
    G=A*(A-1)*(A+1)*(A-2)*(2*A-1)*W*(W+1)
    for f in (q2, d0, N, u, u-1, u-x, u-y, slope):
        G *= mp(f.a)*mp(f.b)
    return G

def Hj(j):
    """I[X^j X(X-1)(X-y)(X-u)], as a polynomial in its endpoint."""
    if not direct: return I([Q()]*j+hull((0,1,y,u)))
    # The elementary symmetric expansion is independent of convolution.
    h=[Q(0)]*(j+6)
    for m in range(4):
        c=sum((prod(ks,start=Q(1)) for ks in combinations(nodes,3-m)), Q(0))
        h[j+2+m]=(-1)**(3-m)*c/(j+2+m)
    return h

Hs=[Hj(j) for j in range(3)]
def Mpol(l,r):
    if not direct: return [l*r/6,-(l+r)/12,Q(1)/20]
    pp=hull((0,l,r))
    # At the variable endpoint V integrate X(X-V)(X-l)(X-r);
    # divide the resulting polynomial by -V^3.
    return sc(quo(su(I([Q()]+pp),[Q()]+I(pp)),hull((0,0,0))),-1)

def first_three(i):
    a=nodes[i]
    ii=[j for j in range(3) if j!=i]
    l,r=(nodes[h] for h in ii)
    bl,br=(bs[h] for h in ii)
    h0,h1,h2=[E(h,a) for h in Hs]
    v=h1/h0
    M=lambda j,h:E(Mpol(j,h),a)
    gl,gr=bl/l*M(r,v),br/r*M(l,v)
    B=v*gl/M(l,r)
    J5=I(p5)
    chi=ip(nodes,[-E(J5,s)/b for s,b in zip(nodes,bs)])
    eps=(E(J5,v)+B*E(chi,v))/E(p5,v)
    S3,S4=E(L,v)+B,E(I(p4),v)+(a0+k*v)*B
    Pv=E(p4,v)
    if direct:
        tu=(S4-eps*Pv)/(u-y)
        ty=S3-eps*E(p3,v)-tu
        comm=(v-y)*ty+(v-u)*tu-w*(u-y)*tu-eps*S3
    else:
        comm=(v-y-eps)*S3-(1+w)*S4+w*eps*Pv
    guard=basic()
    for z in (h0,M(l,r),B,v,v-1,v-x,v-y,v-u):
        guard*=mp(z.a)*mp(z.b)
    # Denominators of operations above are all guarded in the proof.
    eq=[primitive(sat(mp(f.a),guard)) for f in (h2-v*h1,gl-gr,comm)]
    return eq,guard

def resv(f,g):
    if not direct: return f.resultant(g,0)
    m,n=f.degrees()[0],g.degrees()[0]
    fr=[zcoef(f,i) for i in range(m,-1,-1)]
    gr=[zcoef(g,i) for i in range(n,-1,-1)]
    sy=([[zero]*j+fr+[zero]*(n-1-j) for j in range(n)]
      + [[zero]*j+gr+[zero]*(m-1-j) for j in range(m)])
    # Exact subset expansion of the Sylvester determinant.
    dp={0:one}
    for row in sy:
        nxt={}
        for mask,p in dp.items():
            for j,a in enumerate(row):
                if (mask>>j)&1 or not a:continue
                ij=mask | (1<<j)
                nxt[ij]=nxt.get(ij,zero)+(-1)**((mask>>(j+1)).bit_count())*p*a
        dp=nxt
    return dp[(1<<(m+n))-1]

def last():
    # Here A=v. Neither the fifth ratio nor either fifth entry is used.
    g=base=basic()
    for h in (Q(0),Q(1),x,y,u):
        f,d=cle(sn(h));g*=f*d
    for i,s in enumerate(nodes):
        for h in (Q(0),x)+nodes[:i]:
            f=s-h;g*=mp(f.a)*mp(f.b)
    hh=[su(Hs[j+1],[Q()]+Hs[j]) for j in range(2)]
    cc=[]
    for i in range(3):
        l,r=[s for j,s in enumerate(nodes) if j!=i]
        cc.append(sc(Mpol(l,r),bs[i]/nodes[i]))
    fs=[primitive(sat(cle(f)[0],g)) for f in hh+[su(cc[0],cc[j]) for j in (1,2)]]
    pp=[primitive(sat(resv(f,h),base)) for f,h in combinations(fs,2)]
    return sorted(pp,key=lambda h:h.degrees()[1]),base

def rows(f):
    assert f.degrees()[0]==0
    coeff=[fmpz_poly() for _ in range(f.degrees()[1]+1)]
    for (i,j,k),a in f.to_dict().items():
        coeff[j]+=fmpz_poly([0]*k+[int(a)])
    return coeff

def resw(f,g):
    P=wu(f.resultant(g,1))
    if direct:
        ff,gg=rows(f),rows(g)
        m,n=len(ff)-1,len(gg)-1
        cap=m*g.degrees()[2]+n*f.degrees()[2]
        assert P.degree()<=cap
        for t in range(1000,1001+cap):
            a=fmpz_poly([q(t) for q in ff]);b=fmpz_poly([q(t) for q in gg])
            assert a.degree()==m and b.degree()==n
            assert a.resultant(b)==P(t)
    return P

# Low-to-high coefficients. The compact products, not a numerical root list,
# are checked against the full gcd of padded resultants in every placement.
x0=(0,1); xm2=(-2,1); xp=(1,1); tw=(-1,2); qd=(1,-4,1); pos=(1,-1,1)
quart=(1,-3,8,-13,11); q11=(5,-20,11); q7=(7,-22,7); golden=(1,-3,1)
quart5=(1,-5,10,-15,5); octic=(175,-1195,3842,-9034,17794,-18683,9934,-2584,263)
facts=[
 [(x0,2),(tw,2),(xm2,2),(pos,2),(quart,3),(xp,6),(qd,20)],
 [(tw,2),(pos,2),(q11,3),(xm2,4),(q7,4),(golden,6),(qd,8)],
 [(quart5,2),(q7,2),(xp,4),(tw,8),(xm2,8),(pos,8),(qd,28)],
 [(octic,1),(xp,2),(q7,2),(xm2,4),(tw,4),(pos,7),(qd,24)]]
expected_degs=[[88,397],[68,334],[120,542],[164,146,176,226,330]]

import sympy as sp
X,Om=sp.symbols("X Om")
def fpoly(coeff):return sp.Poly.from_list(list(reversed(coeff)),gens=X,domain=sp.QQ)

def check_field(eq,guards,f):
    h=fpoly(f);assert h.is_irreducible
    K=sp.QQ.alg_field_from_poly(h,alias="a")
    alpha=K.unit
    power=[K.one]
    def spec(p):
        data={}
        for (j,n,m),v in p.to_dict().items():
            assert j==0
            while m>=len(power):power.append(power[-1]*alpha)
            data[(int(n),)]=data.get((int(n),),K.zero)+power[m]*int(v)
        return sp.Poly.from_dict(data,Om,domain=K)
    guard=spec(guards)
    if guard.is_zero:return 'whole field violates a guard'
    d=reduce(sp.gcd,(spec(p) for p in eq)).monic()
    deg=d.degree()
    while d.degree()>0:
        e=sp.gcd(d,guard)
        if e.degree()==0:break
        d=d.exquo(e)
    assert d.degree()==0
    return f'{deg} -> 0'

# Both positive-definite quadratics in the quartic decomposition have negative
# discriminant. Check the octic independently by a rational Sturm sequence.
t=fmpq_poly([0,1])
assert fmpq_poly(list(quart))==t**2*(11*t**2-13*t+4)+(4*t**2-3*t+1)
assert 13**2<4*11*4 and 3**2<4*4 and 1<4
def sturm(c):
    p=fmpq_poly(list(c));seq=[p,p.derivative()]
    while seq[-1].degree()>0:
        rem=seq[-2]%seq[-1];assert rem
        seq.append(-rem)
    V=[]
    for sign in (-1,1):
        S=[(v.leading_coefficient()>0)==(sign**v.degree()>0) for v in seq]
        V.append(sum(a!=b for a,b in zip(S,S[1:])))
    return V
assert sturm(octic)==[4,4]
assert fpoly(octic).count_roots(-sp.oo,sp.oo)==0

for i in range(4):
    if i==3:
        eq,guard=last();norms=[resw(eq[0],f) for f in eq[1:]]
    else:
        eq,guard=first_three(i);norms=[resw(eq[1],eq[j]) for j in (0,2)]
    assert [p.degree() for p in norms]==expected_degs[i]
    p=reduce(lambda a,b:a.gcd(b),norms)
    gold=prod((fmpz_poly(list(a))**c for a,c in facts[i]),start=fmpz_poly([1]))
    u0,r=divmod(p,gold);assert u0.degree()==0 and not r
    print(f"Placement {('1','y','u','v')[i]}: full projected degrees "+", ".join(str(n.degree()) for n in norms)+".")
    for f,n in facts[i]:
        if f in (x0,tw,xm2,xp,qd,pos,quart,octic):continue
        print(f"  {f}: {check_field(eq,guard,f)}.")
print("Positive quartic; rational octic Sturm variations at -infinity/+infinity: 4/4.")
print("Every actual formal repeat at raw12 is excluded, with fifth diagonal and fifth taps unrestricted.")
