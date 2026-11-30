from sympy import QQ, factor
from sympy.polys.rings import ring
from math import prod
F=QQ.frac_field("r")
r=F.gens[0]
S,Y=ring("Y",F)
Q=F
def J(p):return S.from_dict({(i+1,):c/(i+1) for (i,),c in p.items()})
def a(p,i):return p.get((i,),Q(0))
def ev(p,x):return p.evaluate(Y,x)
def dp(a,b):return sum((u*v for u,v in zip(a,b)),Q(0))
def fit(nodes,vals):
    return sum((prod((Y-w for j,w in enumerate(nodes) if i!=j),start=S.one)*
               (a/prod((v-w for j,w in enumerate(nodes) if i!=j),start=Q(1)))
               for i,(v,a) in enumerate(zip(nodes,vals))),S.zero)
def disp(p):return factor(p.numer.as_expr())/factor(p.denom.as_expr())
u=-r*(r+1)/(r*r-4*r+1)
la=3*(r-1)*(r-2);g1=Q(1)/6;dg=-2*g1;g2=-g1
hr=r**3/(36*(r-1));hd=dg*(r-Q(1)/2)/la
hu=u**3*(2*r-1)*(5*r*u-10*r-3*u*u+5*u)/(36*(r-1)*(4*r*r*u+r*r-13*r*u+r+4*u))
kap=-hd/dg
ts=[Q(0),Q(1),r,Q(1),u];gs=[Q(0),g1,Q(0),g2,Q(0)];hs=[Q(0),Q(0),hr,hd,hu]
A=[[Q(0)]*5 for _ in range(5)]
A[1][1]=Q(1)/2;A[2][1]=6*hr;A[2][2]=r/2-6*hr/r
Td=Q(1)/2-dg/(r-1);Rt=dg/(r*(r-1));a3=(g2/2+hd-g1*Td)/dg
A[3][1:4]=[Td-a3,Rt,a3]
for i in range(4):A[i][0]=ts[i]-sum(A[i][1:])
P=fit([r,Q(1)],[(dp(A[i],[t**4 for t in ts])-ts[i]**5/5-Q(9)*gs[i]/5)/hs[i] for i in (2,3)])
W=fit([r,Q(1)],[dp(A[i],hs)/hs[i] for i in (2,3)])
p3=fit([Q(0),Q(1),r,u],[Q(0),hd/2,hr,hu])
M4=Y*(Y-Q(1))*(Y-r)*(Y-u)
xi=(1+a(W,1))/a(P,1)
p=p3+M4*xi
V=W+kap-la*a(p,3)-P*xi
assert a(V,1)==-1
zQ=(J(p)-p*V).exquo(M4)
z=-a(zQ,0)/a(zQ,1)
h=ev(p,z)
print("xi",disp(xi),"z",disp(z),"h",disp(h),flush=True)
W31=fit([Q(1),r,u,z],[ev(J(Y*p),x)/ev(p,x) for x in [Q(1),r,u,z]])
R3=a(W31,3)
print("R3",disp(R3),flush=True)
us=[Q(1),r,u]
cu=[Y*prod((Y-i for i in us if i!=t),start=S.one)/(t*prod(t-i for i in us if i!=t)) for t in us]
su=[ev(J(c),u)+la*hu*a(c,3) for c in cu]
re=(hu-g1*su[0])/dg
A[4]=[u-sum(su),su[0]-re,su[1],re,su[2]]
C0=fit([r,Q(1),u],[(dp(A[i],[t**5 for t in ts])-ts[i]**6/6-2*gs[i])/hs[i] for i in (2,3,4)])
DD=la*(a(M4,2)-Y*a(M4,3))+P*(a(M4,3)-Y)+C0
NN=Y*J(M4)-J(Y*M4)
AA=la*a(M4,3)+P
LL=la*a(p3,3)-W-kap
FF=M4*(DD**2*J(p3)+NN*DD*LL)+(NN-p3*DD)*(DD*J(M4)+NN*AA)
q0=FF.exquo(M4**2*Y**2*(Y-u)**2)
assert q0.degree()==1 and ev(q0,z)==0
print("Cleared eliminant scale",disp(a(q0,1)),flush=True)
print("Scalar slope at zC",disp(ev(DD,z)),flush=True)
print("Scalar numerator at zC",disp(ev(NN,z)),flush=True)

D2=r**2-4*r+1
P2=5*r**2-14*r+5
P4=13*r**4-74*r**3+132*r**2-74*r+13
P12=(153*r**12-1996*r**11+11474*r**10-39048*r**9+89265*r**8
     -145530*r**7+171564*r**6-145530*r**5+89265*r**4-39048*r**3
     +11474*r**2-1996*r+153)
B2=7*r**2-19*r+7
assert hu == -r**3*(r+1)**2*(2*r-1)*P2/(36*(r-1)*D2**4)
assert xi == 5*P2/(36*(r-2)*(r-1)**3)
assert z == -2*r*(r-2)*(r+1)*(2*r-1)*B2/(3*(r-1)**2*D2*P2)
assert h == 2*r**3*(r+1)**2*(2*r-1)*B2**3*P12/(729*(r-1)**11*D2**4*P2**3)
assert R3 == -3*(r-1)**2*(r+1)*D2*P4**2/(10*(r-2)*(2*r-1)*P12)
assert 13*P4 == (13*r**2-37*r+13)**2+9*r**2
assert a(q0,1)==3*(r-1)**3*D2**2/(50*(r-2)*(2*r-1)**2*P2)
assert ev(DD,z)==2*r**2*(r-2)**3*(r+1)**2*(2*r-1)**2/(3*(r-1)*P2**3)
assert ev(NN,z)==h*ev(DD,z)
print("Cleared complete C-drop eliminant, true amplitude and positive R3 obstruction verified.")
