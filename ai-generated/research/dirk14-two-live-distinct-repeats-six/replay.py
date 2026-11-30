"""Two live, different repeated clocks escaping the one-repeat charts."""
from poly import ev,cf,add,sub,mul,sc,J,hull,card,inter,act,quot,read
from sympy import QQ, CRootOf, Poly, Rational as Q, symbols
x,y=symbols('x y')
Vp=x*x-3*x+1
VK=Poly(Vp,x)
assert VK.is_irreducible and VK.count_roots(Q(38,100),Q(39,100))==1
a0=CRootOf(Vp,0);K=QQ.algebraic_field(a0)
I,O=K.one,K.zero
a=K.from_sympy(a0);f=a+1
h1=I/6;ha=-I/6;h0=I
hf=(2*a-3)/6
X=[O,I]
M=hull([O,I,a,f])
T3=[1+a,I/2-a]
rowa=[ev(J(p),a)+ha*cf(p,2) for p in card([O,I,a])]
t1=-I/(a-1);ta=I/(a*(a-1));t0=-t1-ta
R0=inter([I,a],[I/2,(rowa[1]*h1+rowa[2]*ha)/ha])
R1=inter([O,I,a],[t1*h1+ta*a*ha,I/2,(rowa[1]*h1+rowa[2]*a*ha)/ha])
T4=inter([O,I,a],[1+a+a*a,9*I/5,(rowa[1]+rowa[2]*a**4-a**5/5)/ha])
d0=ev(R0,O)-t1*h1-ta*ha
row0=[t0-d0,t1,ta,d0]
T=[[O],[O],[I],T3,T4]
agg5=[ev(J(p),f)+hf*ev(act(T,p),f)for p in card([O,I,a,f])]
split5=hf*ev(R0,f)-agg5[1]*h1-agg5[2]*ha-agg5[3]*hf
row5=[agg5[0]-split5,agg5[1],agg5[2],split5,agg5[3]]
A=[[O],[I/2,I/2],rowa,row0,row5]
xs=[O,I,a,O,f];h=[O,h1,ha,h0,hf]
def vec(xs,j):
    return [I if j==0 else t**j for t in xs]
def mark(xs,h,j):
    return [t*s for t,s in zip(vec(xs,j),h)]
T5=inter(xs[1:],[(read(w,vec(xs,5))-g**6/6)/l for w,g,l in zip(A[1:],xs[1:],h[1:])])
R2=inter(xs[1:],[read(w,mark(xs,h,2))/l for w,l in zip(A[1:],h[1:])])
T.append(T5);R=[R0,R1,R2]
q=[f/12,5*f/12,5*f/12,f/12]
ss=[O,I,a,f];hh=[O,h1,ha,hf]
for j in range(6):
    assert read(q,vec(ss,j))==f**(j+1)/(j+1)
for j in (1,2):assert read(q,mark(ss,hh,j))==O
# The second f height is doubled. Its h read uses the former repeat at
# zero; both higher marks have zero Q-action and both f diagonals are zero.
assert row5[-1]==O
row6=[2*row5[0]-q[0]-q[-1]*hf,2*row5[1]-q[1],2*row5[2]-q[2],
      2*row5[3]+q[-1]*hf,2*row5[4]-q[3],O]
A.append(row6);xs.append(f);h.append(2*hf)
for row,g,H in zip(A,xs,h):
    for j,Tj in enumerate(T):
        assert read(row,vec(xs,j))==g**(j+1)/(j+1)+H*ev(Tj,g)
    for j,Rj in enumerate(R):
        assert read(row,mark(xs,h,j))==H*ev(Rj,g)
print('54 exact reads; two different nonflat repeated clocks',flush=True)

def poly(p):
    return Poly.from_list(list(reversed(p)),gens=y,domain=K)
Y=poly(X);one=poly([I]);vf=poly([-f,I]);Mf=poly(M)
def sep_eq(j):
    P=inter(ss,mark(ss,hh,j))
    Pp=poly(P);Tp=poly(act(T,P))
    return Pp,Tp
p1,t1a=sep_eq(1);p2,t2a=sep_eq(2)
P=p2-poly([f])*p1
PP=P.all_coeffs()[::-1]
PP=[K.from_sympy(t) for t in PP]
G=poly(J(PP));Lf=poly(sub(sub(R2,sc(R1,f)),act(T,PP)))
# dM=JM+h T(M); scalar degree-five condition on M(u)(u-Y)
# I(Y)= J(uM)(Y)-Y JM(Y)=-J² M(Y).
TM=poly(act(T,M));JM=poly(J(M))
TM5=poly(act(T,mul(X,M)))-Y*TM
J2=poly(J(J(M)))
E=Y*(Y-poly([f]))
Aq=-TM*E
Bq=Mf*Lf-JM*E+TM*P
Cq=JM*P-Mf*G
res=(Aq*J2**2+Bq*J2*TM5+Cq*TM5**2)
assert not res.is_zero
assert res.exquo(Mf**2*Y**4*vf**4).degree()==0
print("true seventh: homogeneous eliminant supported only on the four old clock values")
