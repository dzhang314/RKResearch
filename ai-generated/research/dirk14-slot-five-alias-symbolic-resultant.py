from sympy import QQ, Symbol, factor, factor_list
from sympy.polys.rings import ring
K=QQ.frac_field("w","t");w,t=K.gens
S,X=ring("X",K)
v=K.one;s=1+w;m=w;l=1-2*w;r=2-w
R=(X-1)*(X-w);q=X*R
D=-(m*s+(4*s*s-21*m)*X)/(10*r);k=l/2
def J(f):
 return S.from_dict({(j+1,):c/(j+1) for (j,),c in f.items()})
def at(f,y):
 return sum((c*y**j for (j,),c in f.items()),K.zero)
def ratio(a):
 sites=(v,w,t)
 return sum((b*(X-y)*(X-z)/((u-y)*(u-z))
     for i,(u,b) in enumerate(zip(sites,a))
     for y,z in [tuple(c for j,c in enumerate(sites) if j!=i)]),S.zero)
B=J(X*q)-X*J(q)
A=X*(m*s+(3*m-s*s)*X)/(6*l)
M=(s**3-3*s*m+3*(s*s-6*m)*X)/(6*l*r)
zv=-v**3/6;zw=w**3*r/(6*l);zt=at(B,t)/at(D,t)
ee=(zt-at(A,t))/at(q,t);P=A+ee*q;M3=M+ee*k
PI=at(M3*zt-J(P),t)
assert PI==t**3*at(R,t)*(m*s+(s*s-6*m)*t)**2/(200*l*r*r*at(D,t)**2)
tau=PI/(at(R,t)*zt)
Q=(X-t)*q
k4=D+(X-t)*k
jQ=J(Q);jXQ=J(X*Q);jP=J(P);jXP=J(X*P)
M4=ratio((at(jXP,v)/zv,at(jXP,w)/zw,(at(jXP,t)+t*PI)/zt))
k5=ratio((at(jXQ,v)/zv,at(jXQ,w)/zw,at(jXQ,t)/zt))
D5=k5-X*k4;B5=jXQ-X*jQ
U1=(M4-X*M3-(t-X)*tau*R)*B5-(jXP-X*jP)*D5
F,U=divmod(U1,X**3*R*(X-t));assert not U
print('F cubic',flush=True)
U2=(jQ*D5-k4*B5)*(B5-P*D5)-Q*D5*((M3-tau*R)*B5-jP*D5)
G,U=divmod(U2,X**4*R**2*(X-t)**2);assert not U
print('G quartic',flush=True)
res=F.resultant(G)

phi=(s+t)*(m+s*t)**2-9*(s+t)**2*m*t+18*(m+s*t)*m*t
theta=(27*s*(s*s-6*m)*(s*s-5*m)*t**4
       +(-3375*m**3-135*m*m*s*s+378*m*s**4-43*s**6)*t**3
       +3*m*s*(2700*m*m-930*m*s*s+77*s**4)*t**2
       -15*m*m*(675*m*m-195*m*s*s+11*s**4)*t
       -125*m**3*s*(2*s*s-9*m))
xi=m*s+(s*s-6*m)*t
d0=m*s+(4*s*s-21*m)*t
b0=3*t*t-5*s*t+10*m
expected=-t*t*w*w*xi**6*phi*theta**2/(16796160000000*(2*w-1)**4*(w-2)**7*d0**4*b0**8)
assert res==expected
print('slot-five third alias: paid cubic/quartic resultant = guarded Phi times Theta^2',flush=True)
