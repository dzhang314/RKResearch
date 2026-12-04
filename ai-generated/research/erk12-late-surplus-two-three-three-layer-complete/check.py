"""Exact clean-node pencil and all twenty possible reflected doubling pairs."""
from pathlib import Path
import runpy
import flint
from flint import nmod_poly, nmod_mat, fq_default_poly_ctx

parent = Path(__file__).resolve().parent
prior = runpy.run_path(str(parent/'../erk12-three-layer-sixty-prefixes-and-twelfth-clean/check.py'))
p,r = 2011,898
h228 = nmod_poly(prior['coeffs'](prior['u228'],228),p)
assert h228.degree()==228 and not h228(r) and h228.derivative()(r)
Y=nmod_poly([0,1],p)
def inv(n):return pow(int(n),-1,p)
def F(z):return z*(132*z**5-330*z**4+300*z**3-120*z*z+20*z-1)
def ft(x,v):return nmod_poly([v*a*pow(x,i+1,p) for i,a in enumerate([-1,20,-120,300,-330,132])],p)
def split(f):
    _,fac=f.factor()
    assert all(g.degree()==1 and e==1 for g,e in fac)
    return sorted(int(-g[0]/g[1]) for g,e in fac)

R=r**3*(6*r*r-15*r+10)%p
clock=(6*r**2-4*r-4)*Y**2+(-18*r**3+29*r**2-14*r+5)*Y+18*r**3-33*r**2+15*r
assert clock.degree()==2 and split(clock)==[1409,1587]
H=Y*(Y-1)*(Y-r)
D=(4-2*r)*Y**2-3*Y+r
M=Y**3*(6*Y*Y-15*Y+10)
found=[]
for s,xs in ((1409,[1191,1305]),(1587,[559,701])):
    a,b,c=H*D,H*(Y-inv(2))*(Y-s),-M+30*(s-r)*inv(r-1)*H*(Y-inv(2))
    j=[f.integral() for f in (a,b,c)]
    l=[((r-Y)*f(1)+(Y-1)*f(r)*inv(R))*inv(r-1) for f in j]
    i=0 if l[0](s) else 1
    w=int(j[i](s))*inv(l[i](s))%p
    assert all(f(s)==w*q(s) for f,q in zip(j,l))
    v,cc=int(a(s)),(int(c(s))+w)%p
    det=(j[2]*l[1]-j[1]*l[2])*v-(j[0]*l[1]-j[1]*l[0])*cc
    quad,rem=divmod(det,Y**2*(Y-1)*(Y-r)*(Y-s))
    assert not rem and quad.degree()==2 and split(quad)==xs
    n9=ft(s,(r-1)*R)-ft(1,w*(r-s)*R)-ft(r,w*(s-1))
    assert n9.degree()==5
    for x in xs:
        def gate(le,je):
            return ft(x,le*(r-1)*R)-ft(1,je*(r-x)*R)-ft(r,je*(x-1))
        n10=gate(int(l[1](x)),int(j[1](x)))
        n10e=gate(int(v*l[2](x)-cc*l[0](x)),int(v*j[2](x)-cc*j[0](x)))
        g=n9.gcd(n10).gcd(n10e)
        if not g.degree():continue
        assert (s,x)==(1409,1305) and g.degree()==1
        t=int(-g[0]/g[1]);assert t==1576
        O=(r-Y)*R*F(t)+(Y-1)*F(r*t)
        Z=(r-1)*R*F(t*Y)
        wx=int(Z(x)/O(x))
        assert (w,wx)==(672,1014)
        k=[-cc*int(b(x)),cc*int(a(x))-v*(int(c(x))+wx),v*int(b(x))]
        dot=lambda f:sum((z*i for z,i in zip(f,k)),Y*0)
        lin=dot(j)*O-dot(l)*Z
        q11,rem=divmod(lin,Y*(Y-1)*(Y-r)*(Y-s)*(Y-x))
        assert not rem and q11.degree()==2 and split(q11)==[32,1292]
        found=[s,x,t,*split(q11)]
assert found==[1409,1305,1576,32,1292]
s,x,t,z1,z2=found
early=[t*z%p for z in [0,1,r,s,x,z1,z2]]
assert early==[0,1576,1515,440,1438,157,1060]
assert len(set(early))==7 and 1 not in early
assert all((2*z-1)%p not in early for z in early)
E=Y*0+1
for z in early:E*=Y-z
fix=F(Y)
Q=(r-Y*inv(t))*R*F(t)+(Y*inv(t)-1)*F(r*t)
assert Q.degree()==1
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
assert [list(map(int,f.coeffs())) for f in (d0,d1,t0,t1)]==[
    [793,1565,249,0,1],[1585,410,1358,1],[0,679,863],[0,883,2003]]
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
print('Full H228 place p=2011: seven clean clocks and a basepoint-free monic quartic pencil.')
print('All 20 doubled-clock choices split completely in the checked extensions. In every grid the nine eligible ratios are nonzero and pairwise distinct.')
