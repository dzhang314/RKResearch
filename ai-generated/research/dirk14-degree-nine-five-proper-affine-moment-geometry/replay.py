from fractions import Fraction
from itertools import permutations
from math import factorial
from flint import arb as A, arb_mat as M, arb_poly as P, ctx

ctx.prec=800
Z=A(0); O=A(1); X=P([0,1])
H=[1,-20,120,-300,330,-132]; J=[1,-27,225,-825,1485,-1287,429]
CEN="""
0.923664805205475608054895422408705515843334809221020379822844466495605474360889332667641522
0.223293184802550283376879919493755981610115022585584219676945425941732318675497018798897297
0.469934695996309851094235131911398408441771115982421669977057362884618266981345380497599684
0.735131341399501904145774470390584216468097433258086393308420930346778690068796452800768969
0.0692561352538457792114789366906961455689144631698497062968072093259423293712103823309090387
-0.143180559587655858933622685830322371312767118552714851435275380263692562741670505347426761
0.399271813136573483987993057541849839025667456279689301859026410705508546422764067807462831
""".split()
def beta(n,j):
    return Fraction(factorial(n)*factorial(j+1),factorial(n+j+2))
def qarb(t):return A(t.numerator)/t.denominator
W=[[qarb(beta(n,j)) for n in range(7)] for j in range(7)]
for v in ([0]+H,[0]+J,[0,0]+J):
    assert all(sum(beta(n,j)*h for n,h in enumerate(v))==0 for j in range(5))
# Seven ordinary first order derivatives, with outward coefficient balls.
class D:
    def __init__(self,x,g=None):
        self.x=A(x);self.g=[Z]*7 if g is None else g
    def __add__(self,o):
        if not isinstance(o,D):o=D(o)
        return D(self.x+o.x,[a+b for a,b in zip(self.g,o.g)])
    __radd__=__add__
    def __neg__(self):return D(-self.x,[-a for a in self.g])
    def __sub__(self,o):return self+(-o)
    def __rsub__(self,o):return (-self)+o
    def __mul__(self,o):
        if not isinstance(o,D):o=D(o)
        return D(self.x*o.x,[a*o.x+self.x*b for a,b in zip(self.g,o.g)])
    __rmul__=__mul__
def hor(p,x):
    y=D(0)
    for t in reversed(p):y=y*x+t
    return y
def prodlin(p,x):
    return [a-b*x for a,b in zip([D(0)]+p,p+[D(0)])]
ps=list(permutations(range(4)))
sgn=lambda p:(-1)**sum(p[i]>p[j] for i in range(4) for j in range(i+1,4))
def vals(v):
    v=[D(t,[O if i==j else Z for j in range(7)]) for i,t in enumerate(v)]
    z=v[:5];a,b=v[5:];p=[D(0),D(1)]
    for t in z[:4]:p=prodlin(p,t)
    rows=[[hor(H,t),hor(J,t),t*hor(J,t),hor([w*(O/(n+1)) for n,w in enumerate(p)],t)] for t in z[:4]]
    dd=D(0)
    for perm in ps:
        w=D(sgn(perm))
        for i,j in enumerate(perm):w=w*rows[i][j]
        dd=dd+w
    p=prodlin(p,z[4]);m=[sum((t*w for t,w in zip(p,row)),D(0)) for row in W]
    vals=[(b*(j+2)-1)*m[j+1]+a*(j+2)*m[j] for j in range(6)]+[dd]
    return M([[t.x]for t in vals]),M([t.g for t in vals])
def nz(v):assert 0 not in v;return v
def close(v):assert 0 in v and abs(v).upper()<A("1e-35"),v
def solve(B,w):return [r[0]for r in B.solve(M([[t]for t in w])).tolist()]
def dot(p,q):return sum((v*w for v,w in zip(p,q)),Z)
def run():
    # mid() makes all endpoints of the centre vector genuine point balls. Zero
    # of the exact rational polynomial system follows from the contraction.
    c=[A(t).mid()for t in CEN];r=A("1e-68")
    box=[t+A(0,r)for t in c];f,J0=vals(c);_,JI=vals(box)
    Y=J0.inv();I=M([[int(i==j)for j in range(7)]for i in range(7)])
    E=I-Y*JI
    L=max(sum((abs(v).upper()for v in row),Z) for row in E.tolist())
    eta=max(abs(t[0]).upper()for t in (Y*f).tolist())
    assert L<A("1e-51") and eta<A("1e-85") and eta+L*r<r
    z=box[:5];a,b=box[5:];z.append(1+a/nz(b))
    for i,t in enumerate(z):
        assert Z<t<O
        for u in z[:i]:assert abs(t-u)>A("0.04")
    for t in [1-b]+[1-i*b for i in range(2,8)]:nz(t)
    jp=X*P(J);hp=X*P(H);V=[hp,jp,X*jp];B=X*(X-z[0]);N=M([[q(t)for q in V]for t in z[:3]]);nz(N.det());nz(jp(z[0]))
    # Independent direct nested-moment and two operational T replays. These
    # are enclosure cross-checks, not the equalities' existence proof.
    for i in (3,4,5):
        w=X
        for t in z[:i+1]:w*=X-t
        for k in range(6-i):
            q=w*X**k;ip=q.integral()
            co=solve(N,[ip(t)for t in z[:3]])
            for t in z[:i+1]:close(ip(t)-dot(co,[v(t)for v in V]))
    qs=[B*X**k for k in range(6)]
    for fixed in ([[Z],[Z,Z]],[[O/11],[-O/9,3*O/13]]):
        T=list(fixed);m=[]
        for p in qs:
            ip=p.integral();t=[ip(z[0])]
            for i in (1,2):t.append(ip(z[i])-dot(T[i-1],[p(x)for x in z[1:i+1]]))
            m.append(solve(N,t))
        for i in (3,4,5):
            t=z[i];w=[p.integral()(t)-dot(v,[q(t)for q in V])for p,v in zip(qs,m)]
            Q=M([[p(x)for x in z[1:i+1]]for p in qs[:i]]);nz(Q.det())
            row=solve(Q,w[:i]);T.append(row)
            for k,p in enumerate(qs):close(dot(row,[p(x)for x in z[1:i+1]])-w[k])
        close(T[-1][-1])
    print("Affine moment branch: seven-equation 7-dimensional contraction, radius 1e-68, L < 1e-51.")
    print("Six positive separated physical clocks. Old scale non-Jacobi. First three V evaluations invertible.")
    print("Nested moduli: 3+2+1 primitives; T reconstructed for two independent early-row presets and all six anchored monomials.")
    print("Last diagonal exactly zero by the moment identity. Geometry only; no physical RK tableau asserted.")
    return z
if __name__=="__main__":run()
