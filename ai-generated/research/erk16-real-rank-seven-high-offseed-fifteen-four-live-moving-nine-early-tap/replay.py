from itertools import combinations, permutations
from math import comb, lcm
from flint import fmpq_poly, fmpz, fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx

prime = 4001
R = fmpz_mod_poly_ctx(prime)
q = {
    7: fmpq_poly([-1, 63, -945, 5775, -17325, 27027, -21021, 6435]) / 6435,
    8: fmpq_poly([1, -80, 1540, -12320, 50050, -112112, 140140, -91520, 24310]) / 24310,
}
assert fmpz(prime).is_prime()
inv = {i: pow(i, -1, prime) for i in range(1, 24)}
for j, P in q.items():
    assert P.degree() == j and P[j] == 1
    for k in range(j):
        assert sum(v/((i+k+1)*(i+k+2)) for i, v in enumerate(P.coeffs())) == 0
assert q[7].gcd(q[8]) == 1

Kc = {j: [int(i.p)*pow(int(i.q), -1, prime) % prime for i in P.coeffs()]
      for j, P in q.items()}
K = {j: R(c) for j, c in Kc.items()}
contexts = {}
def roots(P):
    fac = P.factor()[1]
    if any(e != 1 for _, e in fac):
        return None
    deg = lcm(*(f.degree() for f, _ in fac))
    if deg not in contexts:
        F = fq_default_ctx(prime, deg)
        contexts[deg] = (F, fq_default_poly_ctx(F))
    F, FP = contexts[deg]
    rr = FP([int(v) for v in P.coeffs()]).roots()
    assert len(rr) == P.degree() and all(m == 1 for _, m in rr)
    return F, FP, [r for r, _ in rr]

def right(F, FP, J, b):
    Q = J(FP([b, F.one()-b]))
    return sum((v*inv[i+1]*inv[i+2] for i, v in enumerate(Q.coeffs())), F.zero())

def interpolate(xs, ys):
    out, basis = R.zero(), R.one()
    X = R.gen()
    for x, y in zip(xs, ys):
        u = (y-int(out(x))) * pow(int(basis(x)), -1, prime) % prime
        out += u*basis
        basis *= X-x
    return out

def integ(F, FP, J, mark):
    return FP([F.zero()]*(mark+1) +
              [v*inv[i+mark+1] for i, v in enumerate(J.coeffs())])

from time import monotonic

def det3(r,s,t,inds):
    i,j,k=inds
    return r[i]*(s[j]*t[k]-s[k]*t[j])-r[j]*(s[i]*t[k]-s[k]*t[i])+r[k]*(s[i]*t[j]-s[j]*t[i])

def paired_norm(G):
    ans=roots(G)
    if ans is None: return None
    F,FP,rr=ans
    X=FP.gen()
    K7=FP(Kc[7])
    kv=[K7(x) for x in rr]
    prod=F.one()
    fac=[X-x for x in rr]
    for S in combinations(range(8),5):
        J=FP.one()
        for j in S: J*=fac[j]
        I1,I2=integ(F,FP,J,1),integ(F,FP,J,2)
        U=I1%J
        j0,j1,j2=U,X*U%J,X**2*U%J
        f,g=I2%J,X*I2%J
        k,l=K7%J,X*K7%J
        f,g,k,l,j0,j1,j2=tuple([C[i] for i in range(5)] for C in [f,g,k,l,j0,j1,j2])
        d0,d1,d2=F.zero(),F.zero(),F.zero()
        for i,j in combinations(range(5),2):
            w=det3(j0,j1,j2,[k for k in range(5) if k not in (i,j)])
            if (i+j+1)%2: w=-w
            d0+=w*(f[i]*g[j]-f[j]*g[i])
            d1+=w*(f[i]*l[j]-f[j]*l[i]+k[i]*g[j]-k[j]*g[i])
            d2+=w*(k[i]*l[j]-k[j]*l[i])
        rr3=[i for i in range(8) if i not in S]
        for i in rr3:
            il1,il2=I1(rr[i]),I2(rr[i])
            for j in rr3:
                if i==j: continue
                n=rr[j]*il1-il2
                prod*=d0*kv[i]**2+d1*n*kv[i]+d2*n**2
    cc=[int(i) for i in prod.to_list()]
    assert not any(cc[1:])
    return cc[0] if cc else 0

degree = 2184
xs, ys = [], []
for eta in range(prime):
    value = paired_norm(K[8]+eta*K[7])
    if value is not None:
        xs.append(eta)
        ys.append(value)
    if len(xs) == degree+1:
        break
assert len(xs) == degree+1
M = interpolate(xs,ys)
assert M.degree() == degree and int(M.leading_coefficient()) == 801
print("Oriented determinant norm degree and leading residue at 4001:", M.degree(), int(M.leading_coefficient()), flush=True)

def rank(F, rows):
    M=[list(q) for q in rows]
    n=len(M);m=len(M[0])
    piv=0
    for j in range(m):
        i=next((a for a in range(piv,n) if not M[a][j].is_zero()),None)
        if i is None: continue
        M[i],M[piv]=M[piv],M[i]
        u=F.one()/M[piv][j]
        M[piv]=[v*u for v in M[piv]]
        for k in range(piv+1,n):
            v=M[k][j]
            if not v.is_zero(): M[k]=[a-v*b for a,b in zip(M[k],M[piv])]
        piv+=1
        if piv==n: break
    return piv

fs=M.factor()[1]
assert all(e==1 for _,e in fs)
assert sorted(g.degree() for g,_ in fs)==[4,5,12,14,28,44,383,415,578,701]
print("Squarefree parameter factor degrees:", sorted(g.degree() for g,_ in fs), flush=True)
print("Parameter degree, moving root partition, one oriented candidate, grade-nine rank:", flush=True)
records=[]
for g,e in sorted(fs,key=lambda x:x[0].degree()):
    d=g.degree()
    F=fq_default_ctx(modulus=g)
    FP=fq_default_poly_ctx(F)
    X=FP.gen();eta=F.gen()
    assert FP([int(v) for v in g.coeffs()])(eta).is_zero()
    K7=FP(Kc[7])
    G=FP(Kc[8])+eta*K7
    fac=G.factor()[1]
    assert G.gcd(K7).degree() == 0
    assert all(m==1 for _,m in fac) and not G(0).is_zero() and not G(1).is_zero()
    lin=[i for i,m in fac if i.degree()==1]
    sol=[]
    for A,Xi,B in permutations(lin,3):
        a,x,b=[-f[0]/f[1] for f in [A,Xi,B]]
        J,res=divmod(G,A*Xi*B)
        assert not res and J.degree()==5
        I1,I2,I3=integ(F,FP,J,1),integ(F,FP,J,2),integ(F,FP,J,3)
        assert not K7(a).is_zero() and not K7(b).is_zero()
        Q=I2-x*I1
        r0=I1%J
        r1=(Q-(Q(a)/K7(a))*K7)%J
        cc=[r1,X*r1%J,-r0,-(X*r0%J),-(X**2*r0%J)]
        if rank(F,[[v[i] for v in cc] for i in range(5)])<5:
            sol.append((a,x,b,J,I1,I2,I3,r0,r1))
    assert len(sol)==1
    a,x,b,J,I1,I2,I3,r0,r1=sol[0]
    Q=I3-(a+x)*I2+a*x*I1
    Ra,Rb= -Q(a)/K7(a),-Q(b)/K7(b)
    R1=Ra+(Rb-Ra)*(X-a)/(b-a)
    r2=(Q+R1*K7)%J
    cc0=[r1,X*r1%J]+[-(X**j*r0%J) for j in range(3)]+[FP.zero()]*4
    cc1=[r2,X*r2%J]+[FP.zero()]*3+[-(X**j*r0%J) for j in range(4)]
    rr=[[u[i] for u in cc] for cc in [cc0,cc1] for i in range(5)]
    rk=rank(F,rr)
    assert rk==9
    rec=(d,tuple(sorted(f.degree() for f,_ in fac)),len(sol),rk)
    records.append(rec)
    print(*rec,flush=True)
assert len(records)==10
print("All ten residue fields satisfy the exact independence test.",flush=True)
