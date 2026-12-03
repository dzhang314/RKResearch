"""A real scalar fibre with six separated early roots, not an RK tableau."""
from sympy import Poly,Symbol,Rational as Q, cancel
from shape import c0,pcoef,nodal,test,scl,ev,det,addv,ff,kernel
X=Symbol("X")

def eq(a,b=0):
    assert cancel(a-b)==0,(a,b)
def poly(c):
    return Poly.from_list(list(c)[::-1],X)
def integ(f):
    return sum(c/Q(i+1)for (i,),c in f.terms())
def IX(f):
    return poly([0]+[f.nth(i)/Q(i+1)for i in range(f.degree()+1)])
def m(f):
    return [integ(poly([1,-1])*poly([0]*j+[1])*f)for j in range(3)]

a,b,w,z=Q(1,5),Q(1,2),Q(4,5),Q(9,10)
G=c0(a,b,w,z)
assert G["r"]==Q(4793,38444) and G["rdead"]==Q(25,14)
assert G["Uw"]==-Q(1213283,101602) and G["Uz"]==Q(4092201,355607)
assert G["gamma"]==Q(2979,19688)
assert G["d"]==Q(16551,2960000) and G["Jw"]==Q(37,1500)
amp=Q(1,10**7)
p5=Q(60949,20000)*amp  # 3.04745 times the true signed moment scale
coeff,U,eps=pcoef(G,amp,p5)
P=poly(coeff)
I=[(Q("0.064"),Q("0.069")),(Q("0.203"),Q("0.213")),(Q("0.393"),Q("0.407")),
   (Q("0.600"),Q("0.611")),(Q("0.782"),Q("0.797")),(Q("0.922"),Q("0.935"))]
assert P.eval(0)==0 and P.diff().eval(0)!=0
assert all(P.eval(v)*P.eval(w)<0 for v,w in I)
assert all(I[i][1]<I[i+1][0]for i in range(5)) and 0<I[0][0]<I[-1][1]<1
assert all(not lo<=c<=hi for c in (a,b,w,z)for lo,hi in I)
assert all(P.eval(c)!=0 for c in (a,b,w,z))
print("unique live late mass ratio",G["r"],"; forbidden dead ratio",G["rdead"])
print("exact signed scalar weights times TP",*U,"and effective coefficient",G["gamma"])
print("rational P has 0 and six separated nonzero inner roots off all late labels",I)

Pstar=P*poly([-z,1])
K=Pstar*poly([-w,1])
N4=poly(nodal([a,b,w,1]))
W=P*poly(nodal([a,b,w,z,1]))
for j in range(4):
    eq(integ(poly([1,-1])*poly([0]*j+[1])*P),sum(v*c**j for c,v in zip(G["raw"],U,strict=True)))
for c,v in zip(G["raw"],U,strict=True):
    # Independently integrate the actual scalar cardinal numerator after
    # division by (X-c). With all roots distinct this is exactly B_c(1-c)P(c).
    f=W.exquo(poly([-c,1]))
    Bi=integ(f)/f.eval(c)
    eq(Bi*(1-c)*P.eval(c),v)
    assert Bi!=0
    if c==w:assert Bi!=Q(1,7)
eq(eps,-integ(W))
Qv=((1-a)*(3*(1-b)-2*(1-a))/(2*(1-b)*(1-w))*(a-w)*(a-z))*U[0]+(1-b)/(2*(1-w))*(b-w)*(b-z)*U[1]
d3=(1-w)*(1-b)*(b-a)*Qv/(2*(3*(1-b)-2*(1-a)))
eq(d3+13*eps/36)
Gstar=IX(Pstar)-K.mul_ground(Q(1,9))
eq(integ(poly(nodal([a,b,1]))*Gstar))
ell=addv(scl(ev(a),-(1-b)**2/((1-a)*(3*(1-b)-2*(1-a)))),ev(b))
eq(det(ell,m(Pstar),m(IX(P))))
H=poly([-z+G["gamma"]-w,1])*P
eq(integ(N4*IX(H))+integ(poly([0,1])*W)/5+(-a+12*b+12-9*G["gamma"]-5*w)*eps/45)
print("original integrated scalar cardinals, literal third payment, quiet w, paired determinant and projected mixed quartic all verified exactly")
