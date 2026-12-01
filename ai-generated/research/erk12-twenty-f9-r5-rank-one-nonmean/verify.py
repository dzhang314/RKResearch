"""Exact old-bank identities and original rooted path audit for rank-one non-mean R5."""
import sympy as S
from itertools import product
from functools import lru_cache
Q = S.Rational
Y,r,l = S.symbols("Y r l")
P = Y*(Y-1)
q = P*(Y-r)
I = lambda f,z: S.integrate(f,(Y,0,z))
kap = (3*r-2)/r**3
rho = (1-r)/r**2
theta = Y+(r-2)/(3*r-2)*P
assert S.cancel(kap*r**2/2+rho*r-Q(1,2))==0
assert S.cancel(kap*r**3/3+rho*r**2-Q(1,3))==0
assert S.cancel(theta.subs(Y,r)-1/kap)==0
assert S.cancel(I(theta,l)-l**2*(l*r-2*l+3*r)/(3*(3*r-2)))==0
assert S.factor(I(theta,l).subs(r,2))==l**2/2
F = S.cancel(12*I(q,l)/l**2)
assert F == 3*l*l-4*l*r-4*l+6*r
assert S.factor((2-r)**2*F.subs(l,3*r/(2-r)))==9*r**2*(2*r-1)
assert I(P,l).subs(l,Q(3,2))==0
assert I(q,l).subs(l,Q(3,2))==Q(9,64)
a,b,G,U,J,S6 = S.symbols("a b g u1 Qstar I_half")
M = G*U*S6+J
Z = G*U*S6+J/2
assert S.expand(a*M+b*Z-(a+b)*G*U*S6-(a+b/2)*J)==0

def pure(x,n):
    return x.applyfunc(lambda y:y**n)
def vector_data(A):
    n=A.rows
    c=A*S.ones(n,1)
    C=S.diag(*c)
    d=A*c-pure(c,2)/2
    E=A*pure(c,2)-pure(c,3)/3
    F=A*d
    return c,C,d,E,F
def packet(A,w,D,mode):
    L=S.zeros(5)
    L[:4,:4]=A
    L[4,:4]=w
    c,C,d,e,f=vector_data(L)
    K=S.Matrix.hstack(d,C*d,e,f)
    assert K.rank()==2 and all(D*v==S.zeros(3,1) for v in (d,C*d,e,f))
    assert [D*pure(c,j) for j in range(3)]==[S.eye(3)[:,j] for j in range(3)]
    assert w*S.ones(4,1)==S.Matrix([1])
    assert all((w*pure(c[:4,:],j))[0]==Q(1,j+1) for j in range(3))
    assert (w*d[:4,:])[0]==0
    wr=L[4,:]
    ev=lambda x:S.Matrix([[1,x,x*x]])*D
    assert ev(0)==S.eye(5)[0,:] and ev(1)==S.eye(5)[4,:]
    assert wr*f!=S.zeros(1,1)
    if mode=="spread":
        assert D*C*f!=S.zeros(3,1)
    else:
        r,T=mode
        H=T*L
        assert T[2]!=0 and T[3]!=0 and c[2]==c[3]==r and T[2]*T[3]<0
        assert ev(r)==T
        assert wr==(1-((3*r-2)/r**3)*r-(1-r)/r**2)*S.eye(5)[0,:]+((3*r-2)/r**3)*H+(1-r)/r**2*T
        assert D*C*f==S.zeros(3,1)
        assert D*(S.eye(5)-C)*L*f!=S.zeros(3,1)
        P0=(S.Matrix([[1,Y,Y**2]])*D*L*f)[0]/(wr*f)[0]
        assert S.cancel(P0-theta.subs(globals()["r"],r))==0

# Case A: two genuinely different nonzero old clock entries in the mean.
a0,b0,c0=Q(1,4),Q(1,2),Q(2,3)
j=b0*b0/(2*a0)
p=(c0*c0*(3*b0/2-c0)/(a0*b0))
v=c0*c0*(c0-b0)/b0**2
A=S.Matrix([[0,0,0,0],[a0,0,0,0],[b0-j,j,0,0],[c0-p-v,p,v,0]])
c,C,d,e,f=vector_data(A)
u=S.Matrix([[0,0,f[3],-f[2],0]])
U0=(u*S.Matrix([0,a0*(a0-1),b0*(b0-1),c0*(c0-1),0]))[0]
assert U0 and u[2]*u[3]
E0=S.eye(5)[0,:]
E1=S.eye(5)[4,:]
# D*v = v0 + (v1-v0)Y + alpha*P, alpha inferred from mu.
coef=(u-(u*S.Matrix([0,a0,b0,c0,1]))[0]*E1
         -(u*S.Matrix([1,1-a0,1-b0,1-c0,0]))[0]*E0)/U0
D=S.Matrix.vstack(E0,E1-E0-coef,coef)
packet(A,S.Matrix([[Q(1,4),0,0,Q(3,4)]]),D,"spread")

# Case B: two nonzero opposite aggregate coefficients at the same r.
rr=Q(3,4)
row2=S.Matrix([[-rr,2*rr,0,0]])
H=rr*S.Matrix([[Q(1,6),Q(2,3),Q(1,6),0]])
row3=(H-2*row2)/(-1)
A=S.Matrix.vstack(S.zeros(1,4),S.Matrix([[rr/2,0,0,0]]),row2,row3)
er=S.Matrix([[0,0,2,-1,0]])
coef=(er-rr*E1-(1-rr)*E0)/(rr*(rr-1))
D=S.Matrix.vstack(E0,E1-E0-coef,coef)
kr=(3*rr-2)/rr**3
tr=(1-rr)/rr**2
w=(1-kr*rr-tr)*S.eye(4)[0,:]+kr*H+tr*er[:,:4]
packet(A,w,D,(rr,er))
print("two exact non-mean old bank mechanisms; repeated r aggregate retained")

# Independent unordered rooted shape generation by leaf graft, used only
# to audit the exact outside-history budget and ordering of L/clock.
@lru_cache(None)
def size(t):
    return 1+sum(map(size,t))
def graft(t):
    yield tuple(sorted((*t,())))
    for p,u in enumerate(t):
        for uu in graft(u):
            yield tuple(sorted((*t[:p],uu,*t[p+1:])))
trees={()}
for _ in range(5):
    trees={u for t in trees for u in graft(t)}
assert len(trees)==20 and all(size(t)==6 for t in trees)
def host(t,word):
    u=(t,)
    for a in word:
        u=tuple(sorted((*u,()))) if a=="C" else (u,)
    return u
def histories(t):
    # Descend a unique high child. Realize the path in increasing height,
    # collecting its actual leaf count at each ancestor.
    side=[]
    u=t
    while True:
        high=[s for s in u if size(s)>=6]
        if not high:
            return side
        assert len(high)==1 and all(s==() or s==high[0] for s in u)
        clocks="C"*sum(s==() for s in u)
        old=high[0]
        side.append((size(old),clocks+("L"+side[-1][1] if side else "")))
        u=old
def budget(t,prefix,W,expected):
    ans=histories(host(t,prefix+W))
    assert ans[-1]==(6,prefix+W)
    long=sorted((n,u) for n,u in ans[:-1] if len(u)>2)
    assert long==sorted(expected)
    assert size(host(t,prefix+W))==7+len(prefix+W)<=12
for t in trees:
    budget(t,"","CCC",[])
    budget(t,"L","CCC",[(7,"CCC")])
    for ops in product("CL",repeat=3):
        W="".join(ops)
        budget(t,"C",W,[])
        budget(t,"L",W,[(7,W)])
        budget(t,"CL",W,[(8,W)])
        budget(t,"LC",W,[(7,"C"+W)])
        budget(t,"LL",W,[(7,"L"+W),(8,W)])
print("20 literal size-six shapes; all chronological paired/clock/unary budgets")
print("rank-one non-mean: both regular real first primitives are incompatible")
