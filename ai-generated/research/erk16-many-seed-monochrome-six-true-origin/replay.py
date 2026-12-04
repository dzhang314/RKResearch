"""Exact scalar exclusion for the six-label true-origin monochromatic ERK16 remainder."""
from itertools import combinations, permutations
from flint import fmpq, fmpq_mpoly_ctx, fmpq_poly, nmod_poly, nmod_mpoly_ctx

F = fmpq_mpoly_ctx.get(("a", "d", "Y"))
a, d, Y = F.gens()
K = F.constant
ONE = K(1)
u = 1-d

def coefficient(P, axis, j):
    return F.from_dict({
        tuple(0 if i == axis else e for i, e in enumerate(m)): v
        for m, v in P.to_dict().items() if m[axis] == j
    })

def exact(P, Q):
    value, err = divmod(P, Q)
    assert not err and value*Q == P
    return value

def monic(P):
    return P/P.leading_coefficient()

def gcd(values):
    g = values[0]
    for v in values[1:]:
        g = g.gcd(v)
    return g

def determinant(M):
    n = len(M)
    out = K(0)
    for p in permutations(range(n)):
        v = K((-1)**sum(p[i]>p[j] for i in range(n) for j in range(i+1,n)))
        for i in range(n):
            v *= M[i][p[i]]
        out += v
    return out

def integral(P):
    return F.from_dict({(i,j,m+1): v/(m+1) for (i,j,m), v in P.to_dict().items()})

def endpoint_integral(P, end):
    return integral(P).compose(a,d,end)

def jacobi(n):
    P = Y**(n+1)*(Y-1)**(n+1)
    for _ in range(n):
        P = P.derivative(2)
    P = monic(exact(P,Y*(Y-1)))
    assert all(not endpoint_integral(Y**(j+1)*(1-Y)*P, ONE) for j in range(n))
    return P

JS = [jacobi(n) for n in range(5,10)]
def column(P, H, k, reduce=lambda z: z):
    m = H.degrees()[2]
    for i in range(P.degrees()[2],m-1,-1):
        P = reduce(k*P-coefficient(P,2,i)*Y**(i-m)*H)
    assert not P or P.degrees()[2]<m
    return [coefficient(P,2,i) for i in range(m)]

def minors(H,k,reduce=lambda z: z):
    columns = [column(P,H,k,reduce) for P in JS]
    return [reduce(determinant([[C[i] for C in columns] for i in ids]))
            for ids in combinations(range(6),5)]

# Two right moments solve the low coefficients in terms of the high two.
M = Y**4-8*a**3*Y/7+3*a**4/7
U = Y**3-6*a*a*Y/5+2*a**3/5
V = Y*Y-6*a*Y/5+3*a*a/10
for j in (1,2):
    assert all(not endpoint_integral(Y**j*P,a) for P in (M,U,V))

# Substitute Y=1-X in the left moments, using Y as the dummy X.
def left(P,j):
    return exact(endpoint_integral(Y**j*P.compose(a,d,1-Y),d),d**(j+1))
LA0, LB0, M0 = [left(P,1) for P in (U,V,M)]
LA1, LB1, M1 = [left(P,2) for P in (U,V,M)]
k = LA0*LB1-LA1*LB0
Astar = LB0*M1-LB1*M0
Bstar = LA1*M0-LA0*M1
Qstar = k*M+Astar*U+Bstar*V
assert coefficient(Qstar,2,4)==k

s6 = 432*a**6-1440*a**5-160*a**4+4840*a**3-6300*a*a+3250*a-625
delta = (998352*a**5/110125-474408*a**4/22025-533492*a**3/22025
         +1731098*a*a/22025-250017*a/4405+K(fmpq(12824,881)))
fa0, fa1, fa2 = a-1, 8*a-5, s6
fa_data = [(fa0,K(1),8,1),(fa1,K(fmpq(5,8)),4,65),(fa2,delta,4,19)]

def qpoly(P, axis):
    assert all(all(i==axis or not e for i,e in enumerate(m)) for m in P.to_dict())
    return fmpq_poly([P.to_dict().get(tuple(j if i==axis else 0 for i in range(3)),0)
                      for j in range(P.degrees()[axis]+1)])

H = Qstar*(Y-a)*(Y-u)
D = minors(H,k)
common = gcd(D)
assert common.total_degree()==34
exact(k**10,common)
D = [exact(v,common) for v in D]
assert all(v.degrees()==(28,28,0) for v in D)
# Construct the exact extra condition from the real penultimate stop.
rows = (2,3,4,5)
Vmat = [column(P,H,k) for P in JS]
cofactors=[]
for j in range(5):
    cols=[v for i,v in enumerate(Vmat) if i!=j]
    cofactors.append((-1)**j*determinant([[v[i] for v in cols] for i in rows]))
common = gcd([*cofactors,k**20])
S = sum((exact(q,common)*P for q,P in zip(cofactors,JS)), K(0))

def pquotient(P,H,k):
    Q=K(0)
    for i in range(P.degrees()[2],H.degrees()[2]-1,-1):
        v=coefficient(P,2,i)*Y**(i-H.degrees()[2])
        Q=k*Q+v
        P=k*P-v*H
    return Q

P = pquotient(S,H,k)
P = exact(P,P.gcd(k**25))
right_stop = exact(integral(Y*(Y-a)*Qstar),Y**2*(Y-a)**2)
Bstop = P.resultant(right_stop,"Y")
assert Bstop.degrees()==(156,168,0)
Bstop = exact(Bstop,Bstop.gcd(k**30))

# Only ONE large projection is expanded exactly. The other two
# are exact rational determinants represented by their reductions.
MOD = nmod_mpoly_ctx.get(("a","d","Y"),103)
def as_mod(P):
    return MOD.from_dict({e: int(v.numerator)*pow(int(v.denominator),-1,103)%103
                         for e,v in P.to_dict().items()})
D0 = [as_mod(Dj) for Dj in D]
B0 = as_mod(Bstop)
assert all(v.degrees()==(28,28,0) for v in D0)
assert B0.degrees()[1]==Bstop.degrees()[1]
P0 = D0[4].resultant(D0[5],"d")
P1 = D0[0].resultant(B0,"d")
assert P0.degrees()==(1060,0,0) and P1.degrees()==(5292,0,0)
print("Calculating the one exact rational projection.", flush=True)
R0 = D[3].resultant(D[4],"d")
assert R0.degrees()==(1078,0,0)
N = monic(fa0**64*fa1**16*fa2**16)
remainder = monic(exact(R0,N))
assert remainder.degrees()==(902,0,0)
rem0=as_mod(remainder)
assert rem0.degrees()==remainder.degrees()
assert rem0.gcd(P0).gcd(P1)==1
print("One exact degree-1078 projection plus two modular determinants leaves only the known fibres.", flush=True)

def shift_divide(P,L,reduce):
    Q = K(0)
    for i in range(P.degrees()[1],0,-1):
        z = coefficient(P,1,i)*d**(i-1)
        Q += z
        P = reduce(P-z*L)
    assert not P or not P.degrees()[1]
    return Q,P

def mod103(P, r):
    vals = [0]*(P.degrees()[1]+1)
    for (i,j,l),v in P.to_dict().items():
        assert not l
        c = int(v.numerator)*pow(int(v.denominator),-1,103)
        vals[j] = (vals[j]+c*pow(r,i,103))%103
    return nmod_poly(vals,103)

fac = qpoly(s6,0).factor()
assert len(fac[1])==1 and fac[1][0][0].degree()==6 and fac[1][0][1]==1
for Fa,delta0,m,r in fa_data:
    rd = lambda P: divmod(P,Fa)[1]
    assert not rd(k.compose(a,delta0,Y))
    L = d-rd(delta0)
    quotients = []
    for P in D[:2]:
        P = rd(P)
        for _ in range(m):
            P,err = shift_divide(P,L,rd)
            assert not err
        assert P.degrees()[1]==28-m
        quotients.append(P)
    assert not mod103(Fa,r)
    M0r,M1r = [mod103(P,r) for P in quotients]
    assert M0r.degree()==M1r.degree()==28-m and M0r.gcd(M1r)==1
print("All three generic fibres require k=0.", flush=True)

# At k=0, both Cramer numerators vanish. Remove only d != 0.
KS, AS, BS = [exact(P,d) for P in (k,Astar,Bstar)]
Zs = [P.resultant(Q,"d") for P,Q in combinations([KS,AS,BS],2)]
assert gcd(Zs)==monic(fa0**4*fa1*fa2)

def in_a(P,x):
    return P.compose(x,d,Y)
def specialize_a_field(P,Fa):
    return divmod(P,Fa)[1]

P = gcd([in_a(P,ONE) for P in (k,Astar,Bstar)])
assert P==d*(d-1)**2
print("The singular a=1 fibre has only d=0,1.", flush=True)

def gcd_d(P,Q,Fa):
    rd = lambda P: divmod(P,Fa)[1]
    Fa1 = qpoly(Fa,0)
    def inverse(c):
        g,z,_ = qpoly(c,0).xgcd(Fa1)
        assert g==1
        return F.from_dict({(i,0,0):t for i,t in enumerate(z) if t})
    def rem(P,Q):
        j = Q.degrees()[1]
        p = inverse(coefficient(Q,1,j))
        for i in range(P.degrees()[1],j-1,-1):
            P = rd(P-coefficient(P,1,i)*p*d**(i-j)*Q)
        return P
    while Q:
        P,Q=Q,rem(P,Q)
    return rd(P*inverse(coefficient(P,1,P.degrees()[1])))

for Fa,dl,_,_ in fa_data[1:]:
    rd = lambda P: divmod(P,Fa)[1]
    fibre = gcd_d(gcd_d(rd(k),rd(Astar),Fa),rd(Bstar),Fa)
    assert fibre==rd(d*(d-dl))
    spec = lambda P: rd(P.compose(a,dl,Y))
    l0,m0,n0 = map(spec,(LA0,LB0,M0))
    l1,m1,n1 = map(spec,(LA1,LB1,M1))
    def invert(P):
        g,C,_ = qpoly(P,0).xgcd(qpoly(Fa,0))
        assert g==1
        return F.from_dict({(i,0,0):v for i,v in enumerate(C) if v})
    # Reuse d as the free affine coefficient, not a clock.
    if l0:
        alpha, beta = rd(-invert(l0)*(m0*d+n0)),d
    else:
        alpha,beta = d,rd(-invert(m0)*n0)
    assert not rd(l0*alpha+m0*beta+n0)
    assert not rd(l1*alpha+m1*beta+n1)
    Q = rd(M+alpha*U+beta*V)
    H = rd(Q*(Y-a)*(Y-1+dl))
    M0s, M1s = minors(H,ONE,rd)[:2]
    assert M0s.degrees()[1]==4 and gcd_d(M0s,M1s,Fa)==1
print("Both nontrivial singular affine fibres are excluded.", flush=True)
