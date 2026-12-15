"""Exact Q(alpha) replay of a seven-row shifted ERK word-order-six fixture."""
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import product

@dataclass(frozen=True)
class K:
    """u + v*alpha, with 5*alpha^2 - 5*alpha + 1 = 0."""
    u: Q = Q(0)
    v: Q = Q(0)

    def __post_init__(self):
        object.__setattr__(self, "u", Q(self.u))
        object.__setattr__(self, "v", Q(self.v))

    @staticmethod
    def c(x):
        return x if isinstance(x, K) else K(x)

    def __add__(self, x):
        x = K.c(x)
        return K(self.u + x.u, self.v + x.v)
    __radd__ = __add__

    def __neg__(self):
        return K(-self.u, -self.v)

    def __sub__(self, x):
        return self + -K.c(x)

    def __rsub__(self, x):
        return K.c(x) + -self

    def __mul__(self, x):
        x = K.c(x)
        return K(self.u*x.u-self.v*x.v/5, self.u*x.v+self.v*x.u+self.v*x.v)
    __rmul__ = __mul__

    def inv(self):
        norm = self.u**2 + self.u*self.v + self.v**2/5
        return K((self.u+self.v)/norm, -self.v/norm)

    def __truediv__(self, x):
        return self*K.c(x).inv()

    def __rtruediv__(self, x):
        return K.c(x)*self.inv()

    def __pow__(self, n):
        assert n >= 0
        r = K(1)
        for _ in range(n):
            r *= self
        return r

    def __eq__(self, x):
        x = K.c(x)
        return self.u == x.u and self.v == x.v

    def __repr__(self):
        return str(self.u) if not self.v else f"({self.u}+({self.v})a)"

a = K(0, 1)
d = 1-a
r = Q(2,3)*a
z = [K(0), K(1), a, d, 1-r, 1-r, K(1)]
Y = [1-x for x in z]
Gnorm = [K(1), K(1), K(1), K(1), K(0), K(0), K(1)]
# The unit atom is split between stage 2 and stage 7.
bnorm = [K(Q(1,12)), K(-Q(23,480)), K(Q(5,12)), K(Q(5,12)), K(1), K(1), K(Q(21,160))]
Mnorm = [[K() for _ in range(7)] for _ in range(7)]
Mnorm[1][0] = K(1)
Mnorm[2][1] = a*a/2
Mnorm[2][0] = a-Mnorm[2][1]
Mnorm[3][1] = -Q(3,2)*d*(d-r)
Mnorm[3][2] = d*d*(d-a)/(a*a)
Mnorm[3][0] = d-Mnorm[3][1]-Mnorm[3][2]
for j in range(4):
    Mnorm[4][j] = (bnorm[j]*Y[j]**2/2 - sum(bnorm[i]*Y[i]*Mnorm[i][j] for i in range(j+1,4)))/r
Mnorm[5][4] = r/2
for j in range(6):
    Mnorm[6][j] = (bnorm[j]*Y[j] - sum(bnorm[i]*Mnorm[i][j] for i in range(j+1,6)))/bnorm[6]

# Make the physical last weight 1/42 without changing scalar reads.
scale = [K(1)]*6 + [K(Q(441,80))]
G = [scale[i]*Gnorm[i] for i in range(7)]
b = [bnorm[i]/scale[i] for i in range(7)]
M = [[scale[i]*Mnorm[i][j]/scale[j] for j in range(7)] for i in range(7)]
assert b[6] == Q(1,42)

def dot(v,w):
    return sum(x*y for x,y in zip(v,w))

def mv(M,v):
    return [dot(row,v) for row in M]

def vm(v,M):
    return [dot(v,col) for col in zip(*M)]

def had(v,w):
    return [x*y for x,y in zip(v,w)]

def scale_v(t,v):
    return [t*x for x in v]

def sub(v,w):
    return [x-y for x,y in zip(v,w)]

def rank(rows):
    A = [list(r) for r in rows]
    k = 0
    for j in range(len(A[0])):
        pos = next((i for i in range(k,len(A)) if A[i][j] != 0), None)
        if pos is None:
            continue
        A[k],A[pos] = A[pos],A[k]
        c = A[k][j]
        A[k] = [x/c for x in A[k]]
        for i in range(k+1,len(A)):
            c = A[i][j]
            A[i] = sub(A[i],scale_v(c,A[k]))
        k += 1
    return k

def axis(n,i):
    return [K(int(j==i)) for j in range(n)]

def backward_flag(M,Y,b,n):
    rows = []
    for j in range(1,n+1):
        bj = had(b,[x**(j-1) for x in Y])
        discrepancy = sub(vm(bj,M),scale_v(Q(1,j),had(bj,Y)))
        rows += [vm(w,M) for w in rows] + [had(w,Y) for w in rows] + [discrepancy]
        if j == n:
            return rows

def word_check(M,z,b,G,max_grade):
    rows = []
    for n in range(max_grade+1):
        grade = []
        for w in product("AZ", repeat=n):
            v = G
            coefficient = Q(1)
            for j,l in enumerate(w, start=1):
                v = mv(M,v) if l == "A" else had(z,v)
                if l == "A":
                    coefficient /= j
            assert dot(b,v) == coefficient/(n+1), (n,w,dot(b,v),coefficient)
            grade.append(v)
        rows += grade
    return rows

assert all(M[i][j]==0 for i in range(7) for j in range(i,7))
assert mv(M,G) == had(z,G)
assert vm(b,M) == had(b,Y)
words = word_check(M,z,b,G,5)
print("Seven-row word order six: all 63 words pass exactly.")
assert [rank(words[:2**(g+1)-1]) for g in range(4)] == [1,2,4,6]
print("Forward word ranks to grade three: 1,2,4,6.")
for n,target in [(2,1),(3,2),(4,4),(5,5),(6,6)]:
    assert rank(backward_flag(M,Y,b,n)) == target
L3 = backward_flag(M,Y,b,3)
assert all(row[i]==0 for row in L3 for i in [0,1,2,3,6])
assert rank(L3 + [axis(7,4),axis(7,5)]) == 2
print("True backward ranks L2 through L6: 1,2,4,5,6. L3 is the two raw axes.")
g = backward_flag(M,Y,b,5)
# After omitting coordinates 4,5, the grade-four room vanishes in
# independent complement at first two scored clocks; the extra grade-five
# row has its first nonzero at the reflected zero at physical row 2.
keep = [0,1,2,3,6]
Mt = [[M[i][j] for j in keep] for i in keep]
bt = [b[i] for i in keep]
Yt = [Y[i] for i in keep]
beta = had(bt,Yt)
dis = [sub(had(beta,[x**j for x in Yt]),scale_v(j+1,vm(had(beta,[x**(j-1) for x in Yt]),Mt))) for j in range(1,5)]
assert dis[1] == scale_v(a,dis[0])
first, second = 3,2  # retained originals physically 16 and 15.
E,F = dis[0],dis[2]
g = sub(dis[3],scale_v(dis[3][first]/E[first],E))
f = sub(F,scale_v(F[first]/E[first],E))
g = sub(g,scale_v(g[second]/f[second],f))
assert g[4]==g[3]==g[2]==0 and g[1]!=0 and Yt[1]==0
h = vm(g,Mt)
assert h[4]==h[3]==h[2]==h[1]==0 and h[0]!=0 and h[0]==-g[0]
print("Compressed g debuts at reflected zero; Tg debuts at reflected one.")

# Add a preceding local donor, keeping the same seven-row A block.
# For global a*=1/2, the shifted Legendre value L6(1/2)=-5/16 gives
# bP=1, lambda=105/8 and p(a*)=525/128 in the true terminal pairing.
rho, lam, delta = K(Q(525,128)), K(Q(105,8)), K(Q(1,2))
M8 = [[K() for _ in range(8)]]
M8 += [[G[i]/rho]+M[i] for i in range(7)]
P = [rho]+[K() for _ in range(7)]
T = axis(8,7)
Qlift = [p+lam*t for p,t in zip(P,T)]
b8 = [1/rho]+b
Y8 = [K(1)]+Y
assert mv(M8,P) == [K(0)]+G
assert vm(b8,M8) == had(b8,Y8)
# The next reverse advance is genuinely nonzero at the repeated clock.
g8 = [K()]+[K() if i not in keep else g[keep.index(i)] for i in range(7)]
h8 = vm(g8,M8)
k8 = vm(h8,M8)
assert h8[0] == 0 and k8[0] != 0
assert all(dot(P,w)==0 for w in backward_flag(M8,Y8,b8,6))

def poly_mul(P, Qp):
    v = [Q(0)]*(len(P)+len(Qp)-1)
    for i,x in enumerate(P):
        for j,y in enumerate(Qp):
            v[i+j] += x*y
    return v

def poly_area(P):
    return sum(x/Q(i+1) for i,x in enumerate(P))

def primitive(P):
    return [Q(0)]+[x/Q(i+1) for i,x in enumerate(P)]

def quot_linear(P, a):
    v = [Q(0)]*(len(P)-1)
    v[-1] = P[-1]
    for i in range(len(v)-1,0,-1):
        v[i-1] = P[i]+a*v[i]
    assert P[0]+a*v[0]==0
    return v

D5 = list(map(Q,[-1,20,-120,300,-330,132]))
Fp = [Q(0)]+D5
p = [x*lam.u/2 for x in quot_linear(Fp,Q(1,2))]
assert sum(x/Q(2)**i for i,x in enumerate(p)) == rho
assert sum(p) == lam
c8 = [1-delta*y for y in Y8]
A8 = [scale_v(delta,row) for row in M8]
assert vm(b8,A8) == had(b8,[1-x for x in c8])

def paid_column_words(v, nominal, budget):
    for n in range(budget+1):
        for w in product("AC", repeat=n):
            u, model = v, nominal
            for l in w:
                if l == "A":
                    u, model = mv(A8,u), primitive(model)
                else:
                    u, model = had(c8,u), [Q(0)]+model
            assert dot(b8,u)==poly_area(model), (w,dot(b8,u),poly_area(model))

paid_column_words(Qlift,p,6)
paid_column_words(T,Fp,5)
# Every paid product using only Q and T as leaves, besides inserting
# harmless constants/clock marks already represented here. The cost
# of Q is five; T costs six. A and C each cost one.
sq = had(Qlift,Qlift)
sq_model = poly_mul(p,p)
assert dot(b8,sq) == poly_area(sq_model)
assert dot(b8,had(c8,sq)) == poly_area([Q(0)]+sq_model)
assert dot(b8,mv(A8,sq)) == poly_area(primitive(sq_model))
assert dot(b8,had(Qlift,mv(A8,Qlift))) == poly_area(poly_mul(p,primitive(p)))
assert dot(b8,had(Qlift,T)) == poly_area(poly_mul(p,Fp))
print("Augmented repeated donor: L6P=0, Th opens the repeat; 190 words on Q,T and their five paid products pass.")

# This is a diagnostic *unpaid* shifted square. Take the normalization
# where active seed entries are 1; the two raw entries stay zero.
d2_norm = sub(mv(Mnorm,had(z,Gnorm)),scale_v(Q(1,2),had(had(z,z),Gnorm)))
assert all(d2_norm[i] == 0 for i in range(7) if z[i] != 1)
assert d2_norm[1] == -Q(1,2)
assert dot(bnorm,had(d2_norm,d2_norm)) == -Q(23,3024)
print("Unpaid shifted quadratic defect square: -23/3024 (not zero).")

# Numerical premises for the shared clock-pool growth application.

L3 = backward_flag(A8, [1-c for c in c8], b8, 3)
L5 = backward_flag(A8, [1-c for c in c8], b8, 5)
assert rank(L5)==5
assert rank([[R[i] for i in (5,6)] for R in L3])==2
assert list(c8[1:5]) == [Q(1,2),1,(1+a)/2,(2-a)/2]
assert c8[5] == c8[6] and all(c8[5]!=c for c in c8[1:5])
G = mv(M8,Qlift)
assert G[1:7] == [1,1,1,1,0,0]
assert b8[3:5] == [Q(5,12),Q(5,12)]
Z=[1-y for y in Y8]
R=sub(mv(M8,had(Z,G)),scale_v(Q(1,2),had(had(Z,Z),G)))
assert had(b8,R) == [0,0,Q(23,960),0,0,0,0,Q(-23,960)]
x=(1+a)/2
assert sum(c*x**i for i,c in enumerate(D5)) == (51-112*a)/200!=0
print("Exact fixed suffix: rank-five L5 restriction, rank-two K restriction, and mixed-pairing data.")

# The added raw-clock read: original rows 17 and 18.
assert b8[5:7] == [1,1]
gamma = 1-c8[5]
AR = mv(A8,R)
assert A8[5][2] == (9-15*a)/32 != 0
assert AR[5:7] == [-A8[5][2]/2,0]
assert A8[6][5] == gamma/2 and all(A8[6][i]==0 for i in range(5))
assert mv(A8,AR)[6] == gamma*AR[5]/2 != 0

# The grade-five lift has a nonzero read at the repeated clock.
t=c8[5]
assert t == 1-a/3 != 1
assert sum(q*t**j for j,q in enumerate(p)) == -(357+749*a)/1080 != 0
