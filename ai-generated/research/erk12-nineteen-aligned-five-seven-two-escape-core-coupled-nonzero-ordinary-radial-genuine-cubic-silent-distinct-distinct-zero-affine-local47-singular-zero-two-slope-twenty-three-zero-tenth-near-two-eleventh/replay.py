from pathlib import Path
from hashlib import sha256
from contextlib import redirect_stdout
from io import StringIO
from sympy import symbols,cancel
base=Path(__file__).resolve().parent.parent
pins=[["erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-zero-two-slope-twenty-three-zero-tenth-eleventh","6cf86794070646bd87de87dbaa1e1c53c39c2045bf8a620ae1343d3ee98f51ec"],["erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-zero-two-slope-twenty-three-physical-tenth","419f192c0aa278fc30b82e1e0dd40085b3e950f8bec74c94b5890c7ef55edb49"],["erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-rebate-thirty-two-fourteen-disc","6f76399abc4f32cdacaa390bc27ccf460235adfc5c7a214ca52a4e6d260c001c"],["erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-twelfth-hermite","ffe23d6f307d5e6c7b054919327d576a3b4ef99b567d1df1555a8ae23c2f795e"],["erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-zero-two-e2-slope-twenty-one-complete","205512f66d29710c45ca18e73220478605c912f834864bd32455462cf67b3b8b"]]
for name,d in pins:
 assert sha256((base/name/'SHA256SUMS').read_bytes()).hexdigest()==d
f=base/pins[0][0]/'replay.py'
assert sha256(f.read_bytes()).hexdigest()=='3f1e54c565c50f1403ab438db176a2073b47dafbed984ddaababe3af0b17a76c'
D={'__file__':str(f)}
with redirect_stdout(StringIO()):
    exec(compile(f.read_text(),str(f),'exec'),D)
S,K,C,x,rows=(D[k]for k in ('S','K','C','x','rows'))
Y=K.zero
paid=C.solve_rows(rows[:3],Y)
assert paid==list(map(K,(14,1,32))) and C.row_check(rows,paid,Y)
V=paid[0];W=C.P(Y)-C.m(Y)*V
assert W==K(6) and C.square(C.R(V),C.R.one)(Y)==K.zero
r0=C.init_rows([(Y,V,W)])
rs=[[C.quo(r[0],x-2),*r[1:-1],C.quo(r[-1],x-2)]for r in r0]
I=S['det']([r[:-1]for r in rs],C.R.one)
nums=[]
for j in range(4):
    c=[r[:-1]for r in rs]
    for i in range(4):c[i][j]=-rs[i][-1]
    nums.append(S['det'](c,C.R.one))
H,*tapnums=nums
assert I==19*x*x+10*x+34 and H==44*x**5+6*x**4+12*x**3+24*x*x+18*x+6
U=C.quo(C.square(H,I),(x-1)*C.Q*C.T*(x-Y))
C3=C.quo(U,x-2)
assert U==25*x**4+40*x**3+37*x*x+42*x+35
assert C3.degree()==3 and C3(K(2))==K(13) and S['pgcd'](U,I)==C.R.one
time,xx=symbols('t X')
d=time*xx
D5=132*d**5-330*d**4+300*d**3-120*d*d+20*d-1
Psi=132*d**7/7-330*d**6/6+300*d**5/5-120*d**4/4+20*d**3/3-d*d/2
p=cancel((Psi/time**2-xx**2*D5/2)/time)
assert p.is_polynomial(time,xx) and p.subs(time,0)==-10*xx**3/3
Y,V,W=map(K,(0,14,6))
u0,u1=map(K,(-2,30))
L=K(2)
k=C.k
w0=C.P(L)-C.m(L)*k
assert (k,w0)==(K(30),K(20)) and I(L)==K(36) and H(L)/I(L)==k
assert k+4!=K.zero
vp=-C.square(C.R(k),C.R.one).diff(0)(L)/(k+4)
wp=C.P.diff(0)(L)-C.m.diff(0)(L)*k-C.m(L)*vp
ll=[a(L)/I(L)for a in tapnums]
assert (vp,wp,ll)==(K(12),K(23),list(map(K,(5,23,0))))
print('near-2 actual divided eleventh V,W and receiver-scaled original taps',vp,wp,ll,flush=True)

def psi_paid(X):
    return -10*X**3/3

def features(X,V,W):
    return [X**j*V for j in range(5)]+[X**j*W for j in range(3)]+[psi_paid(X)]

def diff(f):
    a=C.R(f(x,k,w0))
    b=C.R(f(x,K.one,K.zero))-C.R(f(x,K.zero,K.zero))
    d=C.R(f(x,K.zero,K.one))-C.R(f(x,K.zero,K.zero))
    return a.diff(0)(L)+vp*b(L)+wp*d(L)

G=C.old_data_scalar(features,physical=True)
G.extend(map(list,zip(*[C.coe2(C.rem(a,C.T)) for a in features(x,C.VT,C.WT)])))
G.extend((features(Y,V,W),[diff(lambda X,V,W,j=j:features(X,V,W)[j])for j in range(9)]))
det=S['det'](G,K.one)
print('actual near-2 divided grade-seven determinant',det,flush=True)
assert det==K(22)

# Only now apply the genuine grade-seven Hermite implication: the newest tap
# vanishes exactly. Distinct roots of the original integral U cannot both
# have residue 2 because U'(2) is a unit. The remaining cubic is only reduced.
q=C3.monic()
assert q.degree()==3 and U.diff(0)(L)==K(13) and C3(L)==K(13)
assert S['pgcd'](q,I)==C.R.one and S['pgcd'](q,C.T*x*(x-1)*(x-2)*C.Q)==C.R.one
print('unit divided-difference leader and complementary twelfth residue cubic',U.diff(0)(L),q,flush=True)

Z_w=I*C.P-C.m*H
phiI=[x**j*H for j in range(5)]+[x**j*Z_w for j in range(3)]+[psi_paid(x)*I]
for i,Tk in enumerate((lambda X,V,W:X**6,lambda X,V,W:X**3*V,lambda X,V,W:X*W)):
    fit0=C.fit0(Tk)
    ig=lambda X,V,ff=fit0:S['dot'](ff,C.gg(X,V))
    st=lambda X,j=i:X**7/7 if j==0 else X*0
    dt=lambda X,V,W,f=Tk,ff=fit0:f(X,V,W)-S['dot'](ff,C.bb(X,V))
    b=lambda X,V,W,f=ig,g=st:f(X,V)-g(X)
    assert dt(L,k,w0)==K.zero
    da=C.coe2(C.rem(dt(x,C.VT,C.WT),C.T))
    db=dt(Y,V,W)
    rhs=C.old_data_scalar(b,physical=True)
    rhs.extend(C.coe2(C.rem(b(x,C.VT,C.WT),C.T)))
    rhs.extend((b(Y,V,W)+da[0]*u0+da[1]*u1,
                diff(b)+da[0]*ll[0]+da[1]*ll[1]+db*ll[2]))
    cf=S['solve'](G,rhs,K.one)
    assert cf is not None and [S['dot'](row,cf)for row in G]==rhs
    assert b(L,k,w0)==S['dot'](cf,features(L,k,w0))
    bI=b(x,K.zero,K.zero)*I+(b(x,K.one,K.zero)-b(x,K.zero,K.zero))*H
    bI+=(x-2)*sum(a*d for a,d in zip(tapnums,(*da,db)))
    e=bI-S['dot'](cf,phiI)
    R=C.rem(e,q)
    mat=[[(R*x**j%q).get((k,),K.zero)for j in range(3)]for k in range(3)]
    norm=S['det'](mat,K.one)
    print('near-2 eleventh physical complementary X12 residual degree/norm',i,R.degree(),norm,flush=True)
    assert R.degree()==2 and norm==K((1,16,16)[i])
