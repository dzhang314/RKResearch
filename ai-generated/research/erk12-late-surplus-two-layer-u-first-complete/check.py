"""The physical twelfth clean stage, full eighth-grade measurements, and the Cauchy quartic."""
from pathlib import Path
import sys
import sympy as sp
from flint import nmod_poly, nmod_mat, fq_default_poly_ctx

base=Path(__file__).resolve().parent
sys.path.insert(0,str(base/'../erk12-nineteen-protected-two-five-nonfixed-pole-u-first-free-marker'))
from replay import exact_markers, y, t

B,G20,_=exact_markers()
Gp=sp.Poly(G20,y)
assert Gp.degree()==20 and Gp.is_irreducible and Gp.count_roots(-sp.oo,sp.oo)==10
p=1097
X=nmod_poly([0,1],p)
Y=X[1]*363
c=lambda n:X[1]*n
G=nmod_poly(list(map(int,reversed(Gp.all_coeffs()))),p)
assert G.degree()==20 and G(Y)==0 and G.derivative()(Y)!=0
def pick(expression):
    f=sp.Poly(expression,t,y)
    a=[0]*(f.degree(t)+1)
    for (i,j),v in f.terms():a[i]=(a[i]+int(v)*pow(int(Y),j,p))%p
    return nmod_poly(a,p)
u,v=map(pick,B);h=u.gcd(v)
assert (u.degree(),v.degree(),h.degree())==(5,5,1)
T=-h[0]/h[1]
def d5(v):return 132*v**5-330*v**4+300*v**3-120*v*v+20*v-1
def F(v):return v*d5(v)
def JF(v):return 132*v**7/c(7)-55*v**6+60*v**5-30*v**4+c(20)*v**3/c(3)-v*v/c(2)
def P(v):return 3*v*v-15*v+20
def q(v):return v*v-6*v+10
def W0(v):return -v**3*P(v)/c(12)
def roots(poly):
    rr=poly.roots()
    assert poly.degree()==len(rr) and all(e==1 for _,e in rr)
    return sorted((z for z,_ in rr),key=int)
H=Y*Y+Y-8;sig=(8*Y*Y-10*Y-20)/H;nu=(8*sig-20)/3
A=X**2-sig*X+nu
a,b=roots(A)
elly=-4*Y*(Y*Y-Y-5)/(3*P(Y));WY=-Y**4*q(Y)/(6*elly)
my=8*elly*d5(T*Y)-2*Y**3*q(Y)*d5(2*T);qy=2*(Y-2)*Y**3*q(Y)
assert my and qy and d5(2*T)
e=2-qy*d5(2*T)/my
D=6*Y**5-57*Y**4+131*Y**3+210*Y*Y-920*Y+600
N=Y*(Y-10)*(Y-5)*(3*Y*Y-6*Y-2)
R=((3*Y**3+9*Y*Y-32*Y-10)*X**4+(-54*Y**3+18*Y*Y+216*Y+60)*X**3
      +(285*Y**3-420*Y*Y-490*Y-100)*X**2+(-600*Y**3+1200*Y*Y+400*Y)*X
      +440*Y**3-1000*Y*Y)
Wn=X*X*P(Y)*R;Wd=4*(X*D-N)
Z=8*(2-e)*(X*D-N)*d5(T*X)+3*(X-e)*X*P(Y)*R*d5(2*T)
Cq,rem=divmod(Z,(X-2)*(X-Y)*A)
assert not rem and Cq.degree()==2 and Cq.gcd(Wd).degree()==0
x,z=roots(Cq)
assert [int(T),int(e),int(a),int(b),int(x),int(z)]==[986,987,429,513,17,795]
assert F(T*e) and e*D!=N
tau=3*(sig-2)/(20-8*sig);E1=X*(X-1)*(X-2)*(1+tau*X);GS=-3*(X-1)/(4*(2*sig-5))
mu=6*(Y-1)*(Y*Y-Y-5)/(5*Y*Y*(11*Y-25))
dst=X*X*(X-2)**2
un=(E1-GS*dst+mu*W0(X))*Wd-mu*Wn
assert [int(un(x)),int(un(z))]==[240,399]
def W(h):return Wn(h)/Wd(h)
def basic(v):return v**6/c(3)+2*v**4-c(16)*v**3/c(3)-v**7/c(7)
def ell(v):return 4+2*(sig-10)*(v-2)/(3*(sig-5))
def sc(v):return 2+2*(sig-4)*(v-2)/(3*(sig-5))
def U(v,w):return c(4)*(w-W0(v))/c(5)
def U1(v,w):return sc(v)*w-(2*(v**5-w)/c(5)+v**4-c(8)*v**3/c(3)-v**6/c(6))
def BM(v,w):return (sig+2)*U1(v,w)-(nu+2*sig)*U(v,w)
dy=(WY-W0(Y))/(Y*Y*(Y-2)**2)
def measure(v,w,i):
    if i<3:return basic(v)
    h=basic(v)+BM(v,w)
    if i==3:return h
    return h+A(Y)*(ell(v)*w/c(4)+v**4*q(v)/c(24))/dy
labels=[c(2),a,b,Y,x,z]
data=[]
for i,h in enumerate(labels):
    w=W0(h) if i<3 else WY if i==3 else W(h)
    tr=measure(h,w,i)
    data.append([w,h*w,h*h*w,h**3*w,(1-T*h)*JF(T*h),(1-T*h)*tr])
det=nmod_mat([[int(v) for v in row] for row in data],p).det()
assert int(det)==370 and JF(c(1))!=0
early=[0]+[int(T*h) for h in labels]
assert early==[0,875,649,101,296,307,612] and 1 not in early
assert len(set(early))==7 and all((2*h-1)%p not in early for h in early)
Y=X
inv=lambda x:pow(int(x),-1,p)
E=Y*0+1
for h in early:E*=Y-h
fix=F(Y)
Q=Y-(T*e)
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
assert [list(map(int,f.coeffs())) for f in (d0,d1,t0,t1)]==[[912,295,342,0,1],[20,1085,933,1],[0,36,719],[0,210,423]]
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
print('G20 has 10 real roots. The full y=363 place over 1097 fixes t,e; both fifth/sixth-clean choices give a nonzero charge.')
print('The six clean rows and terminal separate all seven eighth-grade directions modulo U (six-by-six determinant 370).')
print('All 20 doubled-clock grids were split completely; all nine eligible ratios on each are nonzero and pairwise distinct.')
