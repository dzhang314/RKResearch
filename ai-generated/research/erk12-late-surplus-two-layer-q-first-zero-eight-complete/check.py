"""The G30 place, the two new commutator roots, and the necessary reverse grids."""
from pathlib import Path
import runpy
import sympy as sp
from flint import nmod_poly,nmod_mat,fq_default_poly_ctx

parent=Path(__file__).resolve().parent
old=runpy.run_path(str(parent/'../erk12-nineteen-two-layer-fourth-dirty-zero-rank-exit/replay.py'))
z,t=old['z'],old['t']
fac=old['u'].factor()[1]
assert sorted((f.degrees()[0],m) for f,m in fac)==[(1,10),(1,15),(2,10),(2,10),(30,1)]
G30=next(f for f,m in fac if f.degrees()==(30,0))
Gco=[int(G30.to_dict().get((i,0),0)) for i in range(31)]
gg=sp.Poly.from_list(Gco[::-1],z,domain=sp.QQ)
assert gg.is_irreducible and gg.count_roots(-sp.oo,sp.oo)==12
base=sp.Poly.from_dict({(i,):int(c) for (i,j),c in old['u'].to_dict().items()},z,domain=sp.QQ)
wanted=gg*sp.Poly(z**15*(z-2)**10*(3*z*z-15*z+20)**10*(3*z*z-9*z+4)**10,z,domain=sp.QQ)
assert base.monic()==wanted.monic()
p=1021
X=nmod_poly([0,1],p); c=lambda n:X[1]*n
G=nmod_poly(Gco,p);Z=c(183)
assert G.degree()==30 and not G(Z) and G.derivative()(Z)
def pick(k):
    f=sp.Poly(old[k].as_expr(),t,z)
    a=[0]*(f.degree(t)+1)
    for (i,j),n in f.terms():a[i]=(a[i]+int(n)*pow(int(Z),j,p))%p
    return nmod_poly(a,p)
f,g=map(pick,("R0","R1"));h=f.gcd(g)
assert (f.degree(),g.degree(),h.degree())==(5,5,1)
T=-h[0]/h[1]
def d5(v):return 132*v**5-330*v**4+300*v**3-120*v*v+20*v-1
def F(v):return v*d5(v)
def roots(f):
    out=f.roots()
    assert f.degree()==len(out) and all(e==1 for _,e in out)
    return sorted([v for v,_ in out],key=int)
P=3*Z**2-15*Z+20
Q0=-2*(3*Z**2-9*Z+4)*X**2+(9*Z**3-21*Z**2-8*Z+20)*X-18*Z**3+66*Z**2-60*Z
a,b=roots(Q0)
H=X*(X-1)*(X-2)*(X-Z); B=H.integral();B1=(X*H).integral()
S0=Z*Z*P*(Z-2);L1=8*d5(Z*T)-Z*Z*P*d5(2*T);L0=S0*d5(2*T)-2*L1
assert L1 and H(a) and H(b)
e=-L0/L1; M=3*(L0+X*L1);Wn=-2*S0*X*d5(T*X)
assert F(T*e)
S5=-(X*(Z-2)**2+Z**2-7*Z+12)/P
L=S5+(3+Z+X)/c(5); J=X*B-B1
k,rem=divmod(M*J-L*Wn,X*(X-2)*(X-Z)*Q0)
assert not rem and k.degree()==2
x,y=roots(k); ud=B*M-Wn/c(5)
assert all(M(h)*ud(h)!=0 for h in (x,y))
assert list(map(int,(T,e,a,b,x,y,ud(x),ud(y))))==[32,47,32,194,485,508,805,61]
early=[0]+[int(T*h) for h in (c(2),Z,a,b,x,y)]
assert early==[0,64,751,3,82,205,941]
assert len(set(early))==7 and 1 not in early and all((2*w-1)%p not in early for w in early)
Y=X;inv=lambda x:pow(int(x),-1,p)
E=Y*0+1
for h in early:E*=Y-h
fix=F(Y);Q=Y-T*e
fx=[-1,20,-120,300,-330,132]
mom=[(inv(i+1)-inv(42))%p for i in range(6)]
lob=Y*0
for j,a in enumerate(fx,1):
    for i in range(j):lob+=a*mom[i]*Y**(j-1-i)
gg,qq,_=(Q**2).xgcd(fix)
assert gg.degree()==0
uu=[(-lob*E*Y**i*(qq/gg[0]))%fix for i in range(5)]
left=nmod_mat([[int(uu[i][j]) for i in (0,1,2)] for j in (3,4,5)],p)
assert left.det()
def pencil(i):
    z=left.solve(nmod_mat([[-int(uu[i][j])] for j in (3,4,5)],p))
    q=Y**i+sum((int(z[j,0])*Y**j for j in range(3)),Y*0)
    tt=uu[i]+sum((int(z[j,0])*uu[j] for j in range(3)),Y*0)
    assert (lob*E*q+Q**2*tt)%fix==0 and tt.degree()<=2 and not tt(0)
    return q,tt
d0,t0=pencil(4)
d1,t1=pencil(3)
assert [list(map(int,f.coeffs())) for f in (d0,d1,t0,t1)]==[[717,792,639,0,1],[13,210,464,1],[0,229,733],[0,957,523]]
assert d0.gcd(d1).degree()==0
half=2*Y-1
def comp(f,x):return sum((int(co)*x**k for k,co in enumerate(f.coeffs())),x*0)
double,rem=divmod(d0*comp(d1,half)-d1*comp(d0,half),Y-1)
assert not rem and double.degree()==6 and double(1) and double.gcd(d1).degree()==0
# If a half comes from the sextic,
# the remaining unknown quartic divides into two known and two unknown roots.
cases=[('base',z,6) for z in early]+[('base',(z+1)*inv(2)%p,6) for z in early]
for f,m in double.factor()[1]:
    assert m==1
    cases.append(('algebraic',f,2*f.degree()))

count=0
for mode,v0,degree in cases:
    Ctx=fq_default_poly_ctx(p,degree,'z',fq_type='FQ_NMOD')
    field=Ctx.base_field()
    embed=lambda f:Ctx([int(c) for c in f.coeffs()])
    if mode=='base':halves=[field(v0)]
    else:
        split_factor=embed(v0).roots()
        assert len(split_factor)==v0.degree() and all(m==1 for z,m in split_factor)
        halves=[z for z,m in split_factor]
    a,b,q,T0,T1=map(embed,(d0,d1,Q,t0,t1))
    e=[field(z) for z in early]
    for u in halves:
        v=2*u-1
        assert u!=v
        pivot=v if u in e else u
        assert b(pivot)!=0
        parameter=-a(pivot)/b(pivot)
        roots=(a+b*parameter).roots()
        assert len(roots)==4 and all(m==1 for z,m in roots)
        nodes=e+[z for z,m in roots]
        assert all(z not in nodes[:i] for i,z in enumerate(nodes))
        assert u in nodes and v in nodes and field(1) not in nodes
        T=T0+T1*parameter
        ratios=[]
        for z in nodes:
            if z==0 or z==v:continue
            den=F(z)
            if den==0:
                assert v==0 and z==u and 2*u==1 and T(z)==0
                continue
            num=(1-z)**2*(v-z)*T(z)*q(z)
            assert num!=0
            val=num/den
            assert val not in ratios
            ratios.append(val)
        assert len(ratios)==9
        count+=1
assert count==20
print('G30 has 12 real roots. z=183 at 1021 gives the complete scale, two early roots and the two twelfth-stage alternatives.')
print('The marker is coprime to F; Am on either fifth clean is nonzero, and the genuinely seventh-grade extra measurement is nonzero.')
print('All 20 reflected doubling grids split; in each the nine eligible ratios are nonzero and pairwise different.')
