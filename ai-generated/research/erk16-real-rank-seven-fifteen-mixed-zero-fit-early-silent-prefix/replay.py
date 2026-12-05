from itertools import combinations
from math import lcm
from flint import fmpq_poly, fmpz, fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx

p = 4001
assert fmpz(p).is_prime()
R = fmpz_mod_poly_ctx(p)
inv = {i: pow(i, -1, p) for i in range(1, 24)}
q = {
    7: fmpq_poly([-1, 63, -945, 5775, -17325, 27027, -21021, 6435])/6435,
    8: fmpq_poly([1, -80, 1540, -12320, 50050, -112112, 140140, -91520, 24310])/24310,
}
for j,P in q.items():
    assert P.degree()==j and P[j]==1
    for k in range(j):
        assert sum(v/((i+k+1)*(i+k+2)) for i,v in enumerate(P.coeffs()))==0
assert q[7].gcd(q[8])==1
radau = fmpq_poly([-4,30,-60,35])/35
for k in range(3):
    assert sum(v/(i+k+2) for i,v in enumerate(radau.coeffs()))==0
Kc = {j:[int(v.p)*pow(int(v.q),-1,p)%p for v in P.coeffs()] for j,P in q.items()}
K = {j:R(c) for j,c in Kc.items()}

contexts = {}
def conic_norm(G):
    fs=G.factor()[1]
    if any(m!=1 for _,m in fs):
        return None
    ext=lcm(*(f.degree() for f,_ in fs))
    if ext not in contexts:
        F=fq_default_ctx(p,ext)
        contexts[ext]=F,fq_default_poly_ctx(F)
    F,FP=contexts[ext]
    raw=FP([int(v) for v in G.coeffs()]).roots()
    assert len(raw)==8 and all(m==1 for _,m in raw)
    y=[F.one()-r for r,_ in raw]
    out=F.one()
    for i,u in enumerate(y):
        for x,z in combinations([r for j,r in enumerate(y) if j!=i],2):
            out*=3*u*u-4*u*(x+z)+6*x*z
    c=[int(v) for v in out.to_list()]
    assert not any(c[1:])
    return c[0] if c else 0

M=R.zero()
basis=R.one()
X=R.gen()
count=0
for eta in range(p):
    val=conic_norm(K[8]+eta*K[7])
    if val is None:
        continue
    M+=basis*((val-int(M(eta)))*pow(int(basis(eta)),-1,p)%p)
    basis*=X-eta
    count+=1
    if count==85:
        break
assert count==85 and M.degree()==84 and int(M.leading_coefficient())==3335
cf=sorted(M.factor()[1],key=lambda d:d[0].degree())
assert all(m==1 for _,m in cf)
assert [g.degree() for g,_ in cf]==[1,1,2,4,4,5,5,6,27,29]
print("Conic norm degree, leading residue, factor degrees:",M.degree(),int(M.leading_coefficient()),[g.degree() for g,_ in cf])

def det3(A):
    return (A[0][0]*(A[1][1]*A[2][2]-A[1][2]*A[2][1])
           -A[0][1]*(A[1][0]*A[2][2]-A[1][2]*A[2][0])
           +A[0][2]*(A[1][0]*A[2][1]-A[1][1]*A[2][0]))

records=[]
for g,_ in cf:
    d=g.degree()
    F=fq_default_ctx(modulus=g)
    FP=fq_default_poly_ctx(F)
    X=FP.gen()
    eta=F.gen()
    G=(FP(Kc[8])+eta*FP(Kc[7]))(1-X)
    fs=G.factor()[1]
    assert all(m==1 for _,m in fs) and not G(0).is_zero() and not G(1).is_zero()
    ext=lcm(*(f.degree() for f,_ in fs))
    if ext>1:
        F=fq_default_ctx(p,d*ext)
        FP=fq_default_poly_ctx(F)
        X=FP.gen()
        ee=FP([int(v) for v in g.coeffs()]).roots()
        assert len(ee)==d and all(m==1 for _,m in ee)
        eta=ee[0][0]
        G=(FP(Kc[8])+eta*FP(Kc[7]))(1-X)
    raw=G.roots()
    y=[z for z,m in raw]
    assert len(y)==8 and all(m==1 for _,m in raw)
    sol=[]
    for i,u in enumerate(y):
        for x,z in combinations([r for j,r in enumerate(y) if i!=j],2):
            if (3*u*u-4*u*(x+z)+6*x*z).is_zero():
                sol.append((u,x,z))
    assert len(sol)==1
    u,x,z=sol[0]
    rem=[w for w in y if w not in (u,x,z)]
    assert len(rem)==5
    rc=dc=bc=0
    for ya in rem:
        af=F.one()-ya
        xi=F.one()-u
        assert not af.is_zero() and not xi.is_zero()
        # The possible distinguished forward source in the four-node rule.
        assert not (35*xi**3-60*xi**2*af+30*xi*af**2-4*af**3).is_zero()
        rc+=1
        theta=xi/af
        for yb in rem:
            if yb==ya:
                continue
            bf=(F.one()-yb)/af
            assert not bf.is_zero()
            J=FP.one()
            for r in [x,z]+[w for w in rem if w not in (ya,yb)]:
                J*=X-(F.one()-r)/af
            assert J.degree()==5 and not J(0).is_zero()
            # L_j = integral_0^1 (X-theta) X^j.
            L=lambda j:F(inv[j+2])-theta*inv[j+1]
            Ij=sum((v*L(j) for j,v in enumerate(J.coeffs())),F.zero())
            j0=J(0)
            A=[[L(j+1) for j in range(3)],
               [L(j+2) for j in range(3)],
               [j0*L(j)-(Ij if j==0 else F.zero()) for j in range(3)]]
            f=[-L(4),-L(5),-j0*L(3)]
            D=det3(A)
            assert not D.is_zero()
            dc+=1
            coeff=[]
            for k in range(3):
                Ak=[[f[i] if j==k else A[i][j] for j in range(3)] for i in range(3)]
                coeff.append(det3(Ak)/D)
            H=FP(coeff+[F.one()])
            assert all(sum((A[i][j]*coeff[j] for j in range(3)),F.zero())==f[i] for i in range(3))
            assert H.degree()==3 and not H(0).is_zero() and not H(theta).is_zero()
            assert H.gcd(J).degree()==0 and H.gcd(H.derivative()).degree()==0
            # No additional physical seed before second active row.
            mask=X*(X-theta)*(X-F.one())*H
            assert mask.degree()==6
            val=sum((v*bf**(j+1)*inv[j+1] for j,v in enumerate(mask.coeffs())),F.zero())
            assert not val.is_zero()
            bc+=1
    assert (rc,dc,bc)==(5,20,20)
    records.append((d,ext,rc,dc,bc))
assert sorted(records)==[(1,4,5,20,20),(1,4,5,20,20),(2,3,5,20,20),
                        (4,4,5,20,20),(4,10,5,20,20),(5,4,5,20,20),(5,4,5,20,20),
                        (6,6,5,20,20),(27,3,5,20,20),(29,4,5,20,20)]
print("Field degree, splitting extension, Radau tests, cubic hull determinants, second-receiver masks:")
for row in sorted(records):
    print(*row)
print("All 50 Radau tests, 200 cubic hull determinant tests and 200 second-receiver masks are nonzero.")
