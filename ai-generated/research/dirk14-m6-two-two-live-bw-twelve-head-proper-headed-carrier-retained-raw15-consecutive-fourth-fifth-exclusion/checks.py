"""Raw15 consecutive fourth/fifth moment obstruction and formal-repeat transfer."""
from pathlib import Path
from hashlib import sha256
from functools import reduce
import os,sys
from flint import fmpq_poly,fmpq
here=Path(__file__).resolve().parent
roots=[Path(r) for r in os.environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(os.pathsep)]
name,digest=next(r for r in (here/"PINNED.tsv").read_text().splitlines()
                 if "-consecutive-zero-fifth-diagonal-exclusion\t" in r).split("\t")
src=next(r/name for r in roots if (r/name/"SHA256SUMS").is_file() and
         sha256((r/name/"SHA256SUMS").read_bytes()).hexdigest()==digest)
sys.path.insert(0,str(src))
from scalar import (x,w,y,u,q2,slope,Q,E,mul,sn,hull,ip,sc,su,add,quo,
                    cle,ex,sat,mp,C,A,W,Z,direct,main_identities)
from algebra import primitive,det,res2
p3,p4,L,D,G,WW=main_identities()
delta=w*(u-y)/(1+w)
N=w*E(p4,u)-E(L,u)
g=A*(A-1)*(A+1)*(A-2)*(2*A-1)*W*(W+1)
for a in (q2,N,u,u-1,u-x,u-y,slope):g*=mp(a.a)*mp(a.b)
K0=quo(add(sc(mul(mul(sn(u+delta),sn(y)),quo(G,sn(x))),N),
            sc(mul(sn(1),WW),delta*delta*(1+w)*u*(u-y))),hull((0,0,1,u)))
n,d=cle(K0)
K=primitive(ex(primitive(sat(n,g*d)),5*A*A-14*A+5))
assert K.degrees()==(2,4,10)
assert not g.gcd(5*A*A-14*A+5).total_degree()
nodes=(Q(1),x,u);B=(-E(L,1),-E(L,x),N)
Ps=[];den=C.constant(1)
for j in range(6):
    r=ip(nodes,[t**(j+1)/b for t,b in zip(nodes,B)])
    a,b=cle(quo(su(mul(hull((0,)*(j+1)),D),mul(WW,r)),hull((0,1,x,u))))
    Ps.append((a,b))
    den=ex(den,den.gcd(b))*b
H=[a*ex(den,b) for a,b in Ps]
gg=g*den
c=reduce(lambda a,b:a.gcd(b),H).gcd(gg)
H=[ex(q,c) for q in H]
assert [p.degrees() for p in H]==[(3,6,11)]*5+[(3,6,12)]
M=[(H[k-1],k*H[k-1],k*k*H[k-1],-k*H[k-2],-k*k*H[k-2]) for k in range(2,7)]
T=primitive(sat(det(M),gg*cle(WW)[0]*Z))
assert T.degrees()==(5,9,20)
Pv=primitive(sat(res2(K,T,0),gg))
assert Pv==(A*A-3*A+1)**3
print("Four original exterior nodes 1,x,u,v: the 5-by-5 determinant and K* project exactly to the third power of x^2-3x+1.")

# At the golden field, divide only the forbidden actual v=y root.
import sympy as sp
V,O,X=sp.symbols('V w X')
F=sp.QQ.alg_field_from_poly(sp.Poly(X*X-3*X+1,X),alias='a')
a=F.unit
powx=[F.one,a]
def spec(f):
    co={}
    for (i,j,k),h in f.to_dict().items():
        while len(powx)<=k:powx.append(powx[-1]*a)
        co[(i,j)]=co.get((i,j),F.zero)+int(h)*powx[k]
    return sp.Poly.from_dict(co,(V,O),domain=F)
ys=spec(cle(sn(y))[0])
a0,b0=spec(K).exquo(ys),spec(T).exquo(ys**3)
assert [(p.degree(V),p.degree(O)) for p in (a0,b0)]==[(1,2),(2,6)]
if direct:
    c1=sp.Poly(a0.as_expr(),V,domain=F.poly_ring(O))
    c2=sp.Poly(b0.as_expr(),V,domain=F.poly_ring(O))
    k0,k1=c1.nth(0),c1.nth(1)
    c0=sp.Poly(sum(c2.nth(i)*(-k0)**i*k1**(2-i) for i in range(3)),O,domain=F)
else:
    c0=a0.resultant(b0).as_poly(O)
assert c0.degree()==9

Z0,Z1=fmpq_poly(),fmpq_poly([1]);mod=fmpq_poly([1,-3,1])
def convert(p):
    s=[Z0]*(p.degree()+1)
    for (i,),c in p.rep.to_dict().items():s[i]=fmpq_poly([fmpq(str(t)) for t in c.to_list()[::-1]])
    return s
def trim(p):
    while p and not p[-1]:p.pop()
    return p
def inv(q):
    h,l,_=q.xgcd(mod)
    assert h==Z1
    return l%mod
def rem(f,b,divide=False):
    f=f[:];q=[Z0]*max(0,len(f)-len(b)+1);bi=inv(b[-1])
    for j in range(len(q)-1,-1,-1):
        t=f[j+len(b)-1]*bi%mod;q[j]=t
        for k,r in enumerate(b):f[j+k]=(f[j+k]-t*r)%mod
    if divide:
        assert not trim(f)
        return trim(q)
    return trim(f)
def gcd(f,b):
    while b:f,b=b,rem(f,b)
    return ([(t*inv(f[-1]))%mod for t in f] if f else f)
Qv=convert(c0)
Gv=convert(sp.Poly(spec(gg).as_expr(),O,domain=F))
while len(Qv)>1:
    qc=gcd(Qv,Gv)
    if len(qc)<=1:break
    Qv=rem(Qv,qc,divide=True)
assert len(Qv)==1
print("Golden field: guarded v=y factors 1 and 3; the remaining true omega norm of degree 9 has no admissible root.")

# One-slot formal repeat, with a literal input at the previous fifth.
J0,Ef,Nf,Vv,Gr,Qr,K,Cc,Bb,Br,Er,Dv=symbols=sp.symbols(
    "Lambda_first epsilon nu T_v g q H_v Lambda_second beta_r H_r beta_first delta_v")
# Normalization implies Lambda_first*H_first= -Lambda_second*H_r and
# Lambda_first*beta_first=1-Lambda_second*beta_r. For a=v,
# eliminating those coefficients yields the true nu*g plus a strict tap term.
from sympy import cancel
actual=(J0*Ef+Cc*Vv)*Dv+Cc*Nf*(Bb*Gr-Br*Qr)
rhs=(J0*(Ef-Nf)+Cc*Vv)*Dv+Nf*Gr
# Since Dv=beta_first*g+Lambda_second*H_r*q/Lambda_first,
# use Lambda_first*Dv=(1-Lambda_second*beta_r)*g+Lambda_second*H_r*q.
assert cancel((actual-rhs).subs(Dv,((1-Cc*Bb)*Gr+Cc*Br*Qr)/J0))==0
k,bb,a,nu,s,t=sp.symbols("k b a nu dprev dcurr")
xi=nu/a
A=(a/k-nu)*t-a*(a/(k+1)-nu)*s
assert cancel(k*(k+1)/a*A-((1-xi*k)*(k+1)*t-a*k*(1-xi*(k+1))*s))==0
print("A formal repeat gives exactly the same earlier determinant, using two actual equal-clock rows, not fictitious distinct samples.")
