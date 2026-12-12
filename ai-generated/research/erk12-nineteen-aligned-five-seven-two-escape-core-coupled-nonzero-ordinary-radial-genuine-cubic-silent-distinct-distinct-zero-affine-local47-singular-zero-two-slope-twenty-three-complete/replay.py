from pathlib import Path
from hashlib import sha256
from contextlib import redirect_stdout
from io import StringIO
from sympy import Poly,symbols,cancel
base=Path(__file__).resolve().parent.parent
pins=[["erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-zero-two-slope-twenty-three-two-tenth-eleventh","70076db7728063511a5de41d6e0a1c5845a55505dcece49fa23ca6c70ff6bbc1"],["erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-zero-two-slope-twenty-three-physical-tenth","419f192c0aa278fc30b82e1e0dd40085b3e950f8bec74c94b5890c7ef55edb49"],["erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-rebate-thirty-two-fourteen-disc","6f76399abc4f32cdacaa390bc27ccf460235adfc5c7a214ca52a4e6d260c001c"],["erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-twelfth-hermite","ffe23d6f307d5e6c7b054919327d576a3b4ef99b567d1df1555a8ae23c2f795e"],["erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-zero-two-e2-slope-twenty-one-complete","205512f66d29710c45ca18e73220478605c912f834864bd32455462cf67b3b8b"],["erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-zero-two-slope-twenty-three-zero-tenth-off-two-eleventh","b408fffdd001ad45af7ad5ce2c2d7f376121a8bb966b3ca5fca9e2684dc6484c"],["erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-zero-two-slope-twenty-three-zero-tenth-near-two-eleventh","c162252299e7462b31a3c93bb1908e43bb2e66ba413f3ced068ed3c078543d98"]]
for name,d in pins:
    assert sha256((base/name/'SHA256SUMS').read_bytes()).hexdigest()==d
f=base/pins[0][0]/'replay.py'
assert sha256(f.read_bytes()).hexdigest()=='48f8dc3b3c87a26513bce3fbfe2591c996c59571e1db828ff548e41e96991235'
D={'__file__':str(f)}
with redirect_stdout(StringIO()):
    exec(compile(f.read_text(),str(f),'exec'),D)
S,K,C,x,rs,H,I,U=(D[j]for j in ('S','K','C','x','rs','H','I','U'))
assert U.degree()==4 and U(K.zero)==K.zero and U.diff(0)(K.zero)==K(15)
assert U(K(2))==K(15) and S['pgcd'](U,I)==C.R.one
Y=K(2)
V=C.k
W=C.P(Y)-C.m(Y)*V
assert (V,W)==(K(30),K(20)) and V+4!=K.zero
vp=-C.square(C.R(V),C.R.one).diff(0)(Y)/(V+4)
wp=C.P.diff(0)(Y)-C.m.diff(0)(Y)*V-C.m(Y)*vp
assert (vp,wp)==(K(12),K(23))
print('actual second filled anchor and divided tenth V,W direction',V,W,vp,wp,flush=True)
tapnums=[]
for j in range(1,4):
    m=[r[:-1]for r in rs]
    for i in range(4):
        m[i][j]=-rs[i][-1]
    tapnums.append(S['det'](m,C.R.one))
print('full paid eleventh quartic, retaining the simple root 0',U,flush=True)
time,xx=symbols('t X')
d=time*xx
D5=132*d**5-330*d**4+300*d**3-120*d*d+20*d-1
Psi=132*d**7/7-330*d**6/6+300*d**5/5-120*d**4/4+20*d**3/3-d*d/2
p=cancel((Psi/time**2-xx**2*D5/2)/time)
assert p.is_polynomial(time,xx) and p.subs(time,0)==-10*xx**3/3

u11=symbols('Y11')
E=S['Ext'](Poly.from_dict(U.monic().to_dict(),u11,domain=K))
Z=E.generator
A=S['Chart'](E,E.zero,E(2))
X=A.x
embed=lambda p:A.R.from_dict({(i,):E(c)for (i,),c in p.items()})
I,H,*T=map(embed,(I,H,*tapnums))
assert S['norm_ext'](I(Z))!=K.zero
V11=H(Z)/I(Z)
W11=A.P(Z)-A.m(Z)*V11
om=[(Z-2)*a(Z)/I(Z)for a in T]
Y,V,W,vp,wp=map(E,(Y,V,W,vp,wp))
u0,u1=map(E,(5,23))

def psi_paid(x):
    return -10*x**3/3

def features(x,v,w):
    return [x**j*v for j in range(5)]+[x**j*w for j in range(3)]+[psi_paid(x)]

def diff10(f):
    a=A.R(f(X,V,W))
    b=A.R(f(X,E.one,E.zero))-A.R(f(X,E.zero,E.zero))
    c=A.R(f(X,E.zero,E.one))-A.R(f(X,E.zero,E.zero))
    return a.diff(0)(Y)+vp*b(Y)+wp*c(Y)

G=A.old_data_scalar(features,physical=True)
G.extend(map(list,zip(*[A.coe2(A.rem(a,A.T)) for a in features(X,A.VT,A.WT)])))
G.append([diff10(lambda u,v,w,j=j:features(u,v,w)[j])for j in range(9)])
G.append(features(Z,V11,W11))
det=S['det'](G,E.one)
gn=S['norm_ext'](det)
print('true alternate-anchor full-quartic grade-seven determinant norm',gn,flush=True)
assert gn==K(22)

# With actual grade-seven rank paid, exact Hermite gives zero newest tap.
# Actual distinct roots allow one monic deflation only, even at residue zero.
# Elementary dense monic division, valid even when the coefficient algebra
# has zero divisors. A sparse package may assume every nonzero product survives.
def divmon(f,g):
    n=g.degree()
    assert isinstance(n,int) and n>=0 and g.get((n,),E.zero)==E.one
    d=max((i for (i,),a in f.items() if a!=E.zero),default=-1)
    a=[f.get((i,),E.zero)for i in range(d+1)]
    b=[g.get((i,),E.zero)for i in range(n)]
    q=[E.zero for _ in range(max(0,d-n+1))]
    for j in range(d,n-1,-1):
        w=a[j]
        q[j-n]=w
        for i in range(n):
            a[j-n+i]=a[j-n+i]-w*b[i]
        a[j]=E.zero
    r=a[:n]
    gl=b+[E.one]
    for k in range(max(n,d+1)):
        u=r[k] if k<len(r) else E.zero
        for j,w in enumerate(q):
            if 0<=k-j<=n:
                u=u+w*gl[k-j]
        assert u==f.get((k,),E.zero)
    p=lambda u:A.R.from_dict({(i,):v for i,v in enumerate(u)if v!=E.zero})
    return p(q),p(a[:n])

mono=embed(U.monic())
cube,rem=divmon(mono,X-Z)
assert rem==A.R.zero and cube.degree()==3 and mono(Z)==E.zero and mono(E.zero)==E.zero
assert -Z*cube.get((0,),E.zero)==E.zero
Z_w=I*A.P-A.m*H
phiI=[X**j*H for j in range(5)]+[X**j*Z_w for j in range(3)]+[psi_paid(X)*I]
for i,Tk in enumerate((lambda x,v,w:x**6,lambda x,v,w:x**3*v,lambda x,v,w:x*w)):
    fit0=A.fit0(Tk)
    ig=lambda x,v,ff=fit0:S['dot'](ff,A.gg(x,v))
    st=lambda x,j=i:x**7/7 if j==0 else x*0
    dt=lambda x,v,w,f=Tk,ff=fit0:f(x,v,w)-S['dot'](ff,A.bb(x,v))
    b=lambda x,v,w,f=ig,g=st:f(x,v)-g(x)
    assert dt(E.zero,E.zero,E.zero)==b(E.zero,E.zero,E.zero)==E.zero
    assert dt(Y,V,W)==E.zero
    da=A.coe2(A.rem(dt(X,A.VT,A.WT),A.T))
    db=diff10(dt)
    rhs=A.old_data_scalar(b,physical=True)
    rhs.extend(A.coe2(A.rem(b(X,A.VT,A.WT),A.T)))
    rhs.extend((diff10(b)+da[0]*u0+da[1]*u1,
                b(Z,V11,W11)+da[0]*om[0]+da[1]*om[1]+db*om[2]))
    cf=S['solve'](G,rhs,E.one)
    if cf is None:
        cf=[]
        for j in range(9):
            m=[a[:]for a in G]
            for k in range(9):m[k][j]=rhs[k]
            cf.append(S['det'](m,E.one)/det)
    assert [S['dot'](row,cf)for row in G]==rhs
    assert b(Y,V,W)==S['dot'](cf,features(Y,V,W))
    bI=b(X,E.zero,E.zero)*I+(b(X,E.one,E.zero)-b(X,E.zero,E.zero))*H
    bI+=(X-2)*(T[0]*da[0]+T[1]*da[1]+T[2]*db)
    R=divmon(bI-S['dot'](cf,phiI),cube)[1]
    rr=[divmon(R*X**j,cube)[1]for j in range(3)]
    mat=[[p.get((k,),E.zero)for p in rr]for k in range(3)]
    norm=S['norm_ext'](S['det'](mat,E.one))
    print('actual distinct twelfth cubic residual degree and norm',i,R.degree(),norm,flush=True)
    assert R.degree()==2 and norm==K((23,39,39)[i])

# Join both grade-seven calibrations on the independent X10 -> 0 branch.
for j,h in ((5,'51899f3fbd6e70489bb97a50effba0ee1a1cafe1740a83aa3ed383015caf74f5'),(6,'a19db7e1171da3f079dc3efd54a528a82f3de8529bf96faf8e650bff564f3908')):
    f=base/pins[j][0]/'replay.py'
    assert sha256(f.read_bytes()).hexdigest()==h
    buf=StringIO()
    with redirect_stdout(buf):
        exec(compile(f.read_text(),str(f),'exec'),{'__file__':str(f)})
    assert buf.getvalue()==(f.parent/'replay.expected.txt').read_text()
print('other tenth alternative: both canonical eleventh replays matched exactly',flush=True)
