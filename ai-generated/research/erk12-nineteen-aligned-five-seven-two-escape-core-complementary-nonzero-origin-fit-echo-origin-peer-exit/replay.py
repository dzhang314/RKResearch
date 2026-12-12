from itertools import combinations
from flint import (fmpq, fmpq_mpoly_ctx, fmpz_mod_mpoly_ctx,
                   fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx)

C = fmpq_mpoly_ctx.get(('p', 'S', 't'))
p, S, t = C.gens()
axes = (p, S, t)
zero, one = C.constant(0), C.constant(1)
d5 = [-1, 20, -120, 300, -330, 132]

def coef(f, axis, k):
    return C.from_dict({tuple(0 if i == axis else j for i, j in enumerate(a)): b
                        for a, b in f.to_dict().items() if a[axis] == k})

def divide(f, g):
    q, r = divmod(f, g)
    assert r == 0, (f.degrees(), g)
    return q

def prem(f, g, axis):
    x = axes[axis]
    m = g.degrees()[axis]
    lead = coef(g, axis, m)
    while f != 0 and f.degrees()[axis] >= m:
        n = f.degrees()[axis]
        f = lead*f-coef(f, axis, n)*x**(n-m)*g
        assert f == 0 or f.degrees()[axis] < n
    return f

def D(x, denominator=one):
    return sum((a*x**j*denominator**(5-j) for j, a in enumerate(d5)), zero)

T=3*S*S-15*S+20
marker=divide(16*D(S*t)-S**3*T*D(2*t),S-2)
assert marker.degrees() == (0,4,5)
assert coef(marker,2,5)==-10560*S**3*(S-4)

def mul(*polys):
    G=[one]
    for A in polys:
        H=[zero]*(len(G)+len(A)-1)
        for i,g in enumerate(G):
            for j,a in enumerate(A):
                H[i+j]+=g*a
        G=H
    return G

R0=[zero,-2*S*t*t,6*t,S-4]
U0=mul([-t,one],[-2*t,one],[-S*t,one])
G0=mul([zero,one],[-2*t,one],[-S*t,one],[p-1,one])
M=[]
for j in range(4):
    row=[]
    for f in ([zero]+R0,[zero]+U0,R0,U0):
        G=mul(G0,f)
        row.append(sum((fmpq(42,i+j+1)*g-g for i,g in enumerate(G)),zero))
    M.append(row)

def det(A, z, modulus=None):
    if len(A)==1:
        return A[0][0]
    out=z
    for i,h in enumerate(A[0]):
        if h != 0:
            out+=(-1)**i*h*det([r[:i]+r[i+1:] for r in A[1:]],z,modulus)
        if modulus is not None:
            out%=modulus
    return out

def cofactor(A,j,z,modulus=None):
    return (-1)**j*det([r[:j]+r[j+1:] for r in A],z,modulus)

E=divide(det(M,zero),(S-2)*t**4)
H=[]
for rows in combinations(M,3):
    c=[cofactor(rows,j,zero) for j in range(4)]
    H.append(divide(c[0]*c[3]-c[1]*c[2],t**3))
assert E.degrees() == (4,7,12) and all(h.degrees() == (6,12,24) for h in H)

N=E.resultant(H[-1],'p')
assert N.degrees() == (0,90,168)
J0=N.resultant(marker,'t')
assert J0.degrees() == (0,1122,0)
J=divide(divide(J0,J0.gcd(J0.derivative('S'))),S)
assert J.degrees() == (0,241,0)

V=divide(D(2*t).resultant(D(S*t),'t'),(S-2)**5)
assert V.degrees() == (0,20,0)
assert divide(J,V).degrees() == (0,221,0)
print('Exact first projection: degree 1122, squarefree guarded degree 241; fixed-ratio factor degree 20.',flush=True)

prime=1609
assert all(prime % n != 0 for n in range(2,41))
R=fmpz_mod_mpoly_ctx.get(('p','S','t'),modulus=prime)
P=fmpz_mod_poly_ctx(prime)
def mod(f):
    return R.from_dict({a:int(b.numerator)*pow(int(b.denominator),-1,prime)%prime
                        for a,b in f.to_dict().items()})
def univariate(f):
    a=mod(f).to_dict()
    return P([int(a.get((0,i,0),0)) for i in range(f.degrees()[1]+1)])
j,virt=univariate(J),univariate(V)
assert j.degree()==241 and j.gcd(j.derivative()).degree()==0
assert virt.degree()==20 and j.gcd(virt).degree()==20
assert all(j(x)!=0 for x in (0,1,2,4))
exact=(N,marker,E,*H,*[x for row in M for x in row])
tables=[mod(a).to_dict() for a in exact]
degrees=[a.degrees() for a in exact]
virtual,no_pair,no_p=0,0,0
for f,m in j.factor()[1]:
    assert m==1
    F=fq_default_ctx(modulus=f,var='s',check_modulus=False)
    Z=fq_default_poly_ctx(F)
    z,ss=Z.gen(),F.gen()
    assert Z([F(int(a)) for a in f.coeffs()])(ss)==0
    powers=[ss**i for i in range(1+max(a[1] for a in degrees))]
    def poly(idx,axis,tt=None):
        values=[F(0) for _ in range(degrees[idx][axis]+1)]
        scale=None if tt is None else [tt**i for i in range(degrees[idx][2]+1)]
        for key,c in tables[idx].items():
            _,a,b=key
            values[key[axis]]+=F(int(c))*powers[a]*(F(1) if scale is None else scale[b])
        return Z(values)

    norm,mark=poly(0,2),poly(1,2)
    assert mark.degree()==5
    gt=norm.gcd(mark)
    assert gt.degree()==1
    tt=-gt[0]/gt[1]
    assert tt!=0

    if virt % f==0:
        virtual+=f.degree()
        continue

    ep,hp=poly(2,0,tt),[poly(i,0,tt) for i in range(3,7)]
    assert ep.degree()==4 or any(a.degree()==6 for a in hp)
    gp=ep
    for h in hp:
        gp=gp.gcd(h)
    if gp.degree()==0:
        no_p+=f.degree()
        continue
    assert gp.degree()==2
    matrix=[[poly(7+4*i+j,0,tt) for j in range(4)] for i in range(4)]
    x=1-z
    Rref=x*((ss-4)*x*x+6*tt*x-2*ss*tt*tt)
    Uref=(x-tt)*(x-2*tt)*(x-ss*tt)
    for rows in combinations(matrix,3):
        c0,c1=[cofactor(rows,i,Z(0),gp) for i in (0,1)]
        r=[(c0*Rref[i]+c1*Uref[i])%gp for i in range(4)]
        q=[(3*z*z*r[3]+4*z*r[2]+6*r[1])%gp,
           (4*z*r[3]+6*r[2])%gp,(6*r[3])%gp]
        def shifts(a,n):
            return [[Z(0)]*i+a+[Z(0)]*(5-len(a)-i) for i in range(n)]
        # Formal degrees three and two, also at rank-loss values.
        res=det(shifts(r,2)+shifts(q,3),Z(0),gp)
        gp=gp.gcd(res)
        if gp.degree()==0:
            break
    assert gp.degree()==0
    no_pair+=f.degree()

assert (virtual,no_p,no_pair)==(20,41,180)
print('At 1609: all 20 virtual ratios have one common scale; 41 ordinary p exclusions and 180 reflected-pair exclusions.',flush=True)

# For reflected p=1 the matched quiet stage is the same physical
# origin peer, not a seventh anchor. The formal variable p now means kappa.
G1=mul([zero,one],[-2*t,one],[-S*t,one])
Rk=[a+p*b for a,b in zip(R0,U0)]
M1=[]
for j0 in range(4):
    row=[]
    for k in range(3):
        G=mul(G1,[zero]*k+Rk)
        row.append(sum((fmpq(42,i+j0+1)*g-g for i,g in enumerate(G)),zero))
    M1.append(row)
E1=[det(list(rows),zero) for rows in combinations(M1,3)]
assert all(a.degrees()==(3,6,15) for a in E1)
N1=E1[0].resultant(E1[1],'p')
assert N1.degrees()==(0,36,81)
J01=N1.resultant(marker,'t')
assert J01.degrees()==(0,504,0)
J1=divide(divide(J01,J01.gcd(J01.derivative('S'))),S*(S-2)*(3*S*S+3*S+2))
assert J1.degrees()==(0,320,0) and divide(J1,V).degrees()==(0,300,0)
j1=univariate(J1)
assert j1.degree()==320 and j1.gcd(j1.derivative()).degree()==0
assert j1.gcd(virt).degree()==20
assert all(j1(x)!=0 for x in (0,1,2,4))
print('Exact origin-pair projection: degree 504, squarefree guarded degree 320.',flush=True)

exact=(N1,marker,*E1)
tables=[mod(a).to_dict() for a in exact]
degrees=[a.degrees() for a in exact]
virtual,no_moments,no_pair=0,0,0

for f,m in j1.factor()[1]:
    assert m==1
    F=fq_default_ctx(modulus=f,var='s',check_modulus=False)
    Z=fq_default_poly_ctx(F)
    z,ss=Z.gen(),F.gen()
    assert Z([F(int(a)) for a in f.coeffs()])(ss)==0
    powers=[ss**i for i in range(1+max(a[1] for a in degrees))]
    def poly1(idx,axis,tt=None):
        values=[F(0) for _ in range(degrees[idx][axis]+1)]
        scale=None if tt is None else [tt**i for i in range(degrees[idx][2]+1)]
        for key,c in tables[idx].items():
            _,a,b=key
            values[key[axis]]+=F(int(c))*powers[a]*(F(1) if scale is None else scale[b])
        return Z(values)

    n,mark=poly1(0,2),poly1(1,2)
    assert mark.degree()==5
    gt=n.gcd(mark)
    assert gt.degree()==1
    tt=-gt[0]/gt[1]
    assert tt!=0
    if virt%f==0:
        virtual+=f.degree()
        continue

    es=[poly1(i,0,tt) for i in range(2,6)]
    assert any(g.degree()==3 for g in es)
    g=es[0]
    for u in es[1:]:
        g=g.gcd(u)
    if g.degree()==0:
        no_moments+=f.degree()
        continue

    x=1-z
    ra=x*((ss-4)*x*x+6*tt*x-2*ss*tt*tt)
    rb=(x-tt)*(x-2*tt)*(x-ss*tt)
    r=[(Z(ra[i])+z*rb[i])%g for i in range(4)]
    q=[(3*r[3]+4*r[2]+6*r[1])%g,(4*r[3]+6*r[2])%g,(6*r[3])%g]
    def shifts1(a,n):
        return [[Z(0)]*i+a+[Z(0)]*(5-len(a)-i) for i in range(n)]
    res=det(shifts1(r,2)+shifts1(q,3),Z(0),g)
    assert g.gcd(res).degree()==0
    no_pair+=f.degree()

assert (virtual,no_moments,no_pair)==(20,120,180)
print('Origin pair at 1609: 20 virtual ratios have one common scale; 120 moment exclusions and 180 reflected-pair exclusions.',flush=True)
