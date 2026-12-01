"""Exact actual moved-s clean rank-two earliest gates and signed real quadratic-completion-free mesh."""
import sympy as S
from fractions import Fraction
Q=S.Rational
eq=lambda a,b=0:S.cancel(a-b)==0
Y,h,a,b,z,e,w=S.symbols("Y h a b Fp Delta Fu")
p,s,u,tau=Q(1),Q(1,2),Q(2,3),Q(59,3)
D=lambda x:x*(x-1)
I=lambda x:x**3/3-x*x/2
P=lambda x:x*x/2-x**4/4
G=lambda x:x**3-x
nodes=[p,s,u]
C=[1/S.prod(x-y for y in nodes if y!=x)for x in nodes]
ws=C[1]/I(s)
M=lambda j:z+ws*s**j+w*u**j
ds=(M(3)/3-M(2)/2-e*D(u))/D(s)
hp=M(2)/2-ds*s-e*u
H1=ds*(P(s)+(s+1)*I(s))+e*(P(u)+(s+1)*I(u))+hp*(Q(1,4)-(s+1)/6)
H2=M(5)/5-ds*s**4-e*u**4-hp
mat,col=S.linear_eq_to_matrix([H1,H2],z,w)
assert mat.det()==-Q(1,3645)
F0,F2=(mat.inv()*col).applyfunc(S.factor)
J=S.factor((ds*I(s)+e*C[2]/w-hp/6).subs({z:F0,w:F2},simultaneous=True))
f,g0=S.fraction(J)
assert S.Poly(f,e).monic()==S.Poly((64*e-729)*(64*e+15795),e).monic()
ee=-Q(15795,64)
assert g0.subs(e,ee)!=0
w0,w2=[F.subs(e,ee)for F in (F0,F2)]
assert (w0,w2)==(-Q(10233,16),Q(3645,4))
dp,du=C[0]/w0,C[2]/w2
assert (dp,I(s),du)==(-Q(32,3411),-Q(1,12),-Q(8,405))
k=ee/w0
g=(I(p)-dp-k*D(u))/D(s)
beta=(I(u)-du)/D(s)
assert (k,g,beta)==(Q(585,1516),Q(976,3411),Q(56,135))
wts=[w0,ws,w2]
di=[dp,I(s),du]
Pi=[P(p)+g*G(s)+k*G(u),P(s),P(u)+beta*G(s)]
assert sum(w*v for w,v in zip(wts,Pi))==Q(9,64)
assert sum(w*v*y for w,v,y in zip(wts,Pi,nodes))==tau*Q(9,64)
assert sum(w*v for w,v in zip(wts,di))==sum(w*v*y for w,v,y in zip(wts,di,nodes))==0
assert dp!=-Q(1,6)
print("live exact early s=1/2,u=2/3, horizon 59/3, both pooled taps and earlier u<-s; true dirty and pure moment gates")

# Actual first p1 and earlier low-profile frame, with an independent symbolic geometry.
da=-a*a/2;x=b*(b-a)/(a*(2-3*a));db=a*x-b*b/2
cg=3*a*b-2*a-2*b+3
delta=2*(a-1)*(3*a-2)*(b-1)/a
A0=-a*(3*b-2)/2
cd= -3*a*b+3*a+3*b-2
for y,d in [(a,da),(b,db),(Q(1),Q(0)),(Q(0),Q(0))]:
    assert eq(y**3,y+cg*y*(y-1)+delta*d)
    assert eq(y*d,A0*y*(y-1)+cd*d)
assert eq(S.Matrix([[1,y,y*y,d]for y,d in [(0,0),(a,da),(b,db),(1,0)]]).det(),
          -a*a*b*(a-b)/(2*(3*a-2)))
print("actual clean first-four old frame and aliased c^3,Cd, live dirty amplitude; no independent mu payment")

# A complete exact, distinct, signed scalar degree-11 mesh satisfying the two paid dirty ratios.
X=[Q(0),Q(1),p/tau,s/tau,u/tau]
B=S.prod(Y-x for x in X)
C=[S.cancel(B/(Y-x))for x in X[2:]]
IT=lambda f:sum(c/(j+1)for (j,),c in S.Poly(f,Y).terms())
R=[B,Y*B,C[1]*di[1]/(tau-s)-C[0]*di[0]/(tau-p),
          C[2]*di[2]/(tau-u)-C[0]*di[0]/(tau-p)]
M=S.Matrix([[IT(r*Y**j)for j in range(6)]for r in R])
assert M[:,:4].det()==Q(52375687039,11281184069655545074695456000000)
Pr=(1728397672287*Y**5-8641988361435*Y**4+13339204998735*Y**3-8607451072215*Y**2+2334020072715*Y-204740457616)/1728397672287
assert all(IT(r*Pr)==0 for r in R)
Q10=S.expand(B*Pr)
cf=sum(c*Y**j/(k-j)for (k,),c in S.Poly(Q10,Y).terms()for j in range(k))
assert S.gcd(Q10,cf)==S.gcd(Q10,S.diff(Q10,Y))==1
br=S.Poly(Pr,Y).intervals(eps=Q(1,10**50))
assert len(br)==5 and all(m==1 for _,m in br)
J=[tuple(map(Fraction,b))for b,_ in br]
expected=[(".16554",".16556"),(".41348",".41350"),(".67906",".67909"),
          (".89515",".89518"),("2.84670","2.84674")]
assert all(Fraction(x)<l<h<Fraction(y)for (x,y),(l,h)in zip(expected,J))
def sg(f,J):
    x=(Fraction(0),Fraction(0))
    for c in S.Poly(f,Y).all_coeffs():
        t=[a*b for a in x for b in J];q=Fraction(c)
        x=(min(t)+q,max(t)+q)
    assert x[0]*x[1]>0
    return 1 if x[0]>0 else -1
all0=[(Fraction(q),Fraction(q))for q in X]+J
sgn=[sg(cf,I)*sg(S.diff(Q10,Y),I) for I in all0]
assert len(sgn)==10 and 0 not in sgn
A,B=(J[0][0]*tau,J[0][1]*tau),(J[1][0]*tau,J[1][1]*tau)
assert A[0]>3 and A[1]<4 and B[0]>8 and B[1]<9
print("exact five distinct real free nodes (one exterior), all ten scalar cardinal masses live with signs",sgn)
