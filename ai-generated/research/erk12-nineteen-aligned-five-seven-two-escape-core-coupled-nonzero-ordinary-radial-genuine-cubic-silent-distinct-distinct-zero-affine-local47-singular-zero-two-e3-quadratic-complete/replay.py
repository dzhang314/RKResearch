from pathlib import Path
from hashlib import sha256
from contextlib import redirect_stdout
from io import StringIO
from sympy import Poly, symbols, cancel

base=Path(__file__).resolve().parent.parent
pins=[["erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-zero-two-e3-quadratic-compensated-eleventh","bfebe7263c8375931bb3bd97806e3a77618532f5519c64f55191478c959d0940"],["erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-zero-two-e3-quadratic-physical-tenth","6f463cac397cc79eb56db98b689abcc616e46266b8806e767b40bc9bb265bde4"],["erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-rebate-thirty-two-fourteen-disc","6f76399abc4f32cdacaa390bc27ccf460235adfc5c7a214ca52a4e6d260c001c"],["erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-twelfth-hermite","ffe23d6f307d5e6c7b054919327d576a3b4ef99b567d1df1555a8ae23c2f795e"],["erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-zero-two-e2-slope-twenty-one-complete","205512f66d29710c45ca18e73220478605c912f834864bd32455462cf67b3b8b"]]
for name,sha in pins:
 assert sha256((base/name/'SHA256SUMS').read_bytes()).hexdigest()==sha
old=base/pins[0][0]/'replay.py'
assert sha256(old.read_bytes()).hexdigest()=='dc8d62e5599539fcc076e4aed5ca3c21c49d1d2564fbc0a0961eab508a9e2211'
a={'__file__':str(old)}
with redirect_stdout(StringIO()):
 exec(compile(old.read_text(),str(old),'exec'),a)
C,L,z,x,S,H,I,U,r11=(a[k]for k in ('C','L','z','x','S','H','I','U','r11'))
kap=-(80*z+5)/12

t,sym=symbols('t X')
d=t*sym
D5=132*d**5-330*d**4+300*d**3-120*d*d+20*d-1
psi=132*d**7/7-330*d**6/6+300*d**5/5-120*d**4/4+20*d**3/3-d*d/2
p=cancel((psi/t**2-sym**2*D5/2)/t)
assert p.is_polynomial(t,sym) and p.subs(t,0)==-10*sym**3/3

Y=L(2);V=C.k;W=C.P(Y)-C.m(Y)*V
assert (V,W)==(-22*z-3,23*z-16)
vp=-C.square(C.R(V),C.R.one).diff(0)(Y)/(V+4)
wp=C.P.diff(0)(Y)-C.m.diff(0)(Y)*V-C.m(Y)*vp
assert (vp,wp)==(-22*z-4,23*z-11)
print('actual second filled anchor and divided tenth V,W direction',V,W,vp,wp)
assert I==23*x*x+x*(17*z-16)+15*z-13
tapnums=[]
for j in range(1,4):
 cols=[r[:-1]for r in r11]
 for i in range(4):cols[i][j]=-r11[i][-1]
 tapnums.append(S['det'](cols,C.R.one))
assert U==x**4*(3*z-12)+x**3*(23-16*z)+x*x*(8-8*z)+x*(2*z-14)+14*z-21
assert U.degree()==4 and U(Y)==L(22) and S['pgcd'](U,I)==C.R.one
print('paid true U11 full quartic in the common quadratic field',U)

E=S['Ext'](Poly.from_dict(U.monic().to_dict(),symbols('Y11'),domain=L))
Z=E.generator
A=S['Chart'](E,E.zero,E(2),E(kap))
X=A.x
embed=lambda p:A.R.from_dict({(i,):E(v)for (i,),v in p.items()})
I,H,*T=map(embed,(I,H,*tapnums))
assert S['norm_ext'](I(Z))!=L.zero
V11=H(Z)/I(Z)
W11=A.P(Z)-A.m(Z)*V11
om=[(Z-2)*a(Z)/I(Z)for a in T]
Y,V,W,vp,wp=map(E,(Y,V,W,vp,wp))
u0,u1=map(E,(9-9*z,14))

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
G.append([diff10(lambda x,v,w,j=j:features(x,v,w)[j])for j in range(9)])
G.append(features(Z,V11,W11))
det=S['det'](G,E.one)
gn=S['norm_ext'](det)
assert gn==-17*z-2 and gn!=L.zero
print('actual alternate-anchor grade-seven determinant norm',gn)

mono=embed(U.monic())
cube=A.quo(mono,X-Z)
assert cube.degree()==3 and mono(Z)==E.zero
Z_w=I*A.P-A.m*H
phiI=[X**j*H for j in range(5)]+[X**j*Z_w for j in range(3)]+[psi_paid(X)*I]
for i,Tk in enumerate((lambda x,v,w:x**6,lambda x,v,w:x**3*v,lambda x,v,w:x*w)):
    fit0=A.fit0(Tk)
    ig=lambda x,v:S['dot'](fit0,A.gg(x,v))
    st=lambda x:x**7/7 if i==0 else x*0
    dt=lambda x,v,w:Tk(x,v,w)-S['dot'](fit0,A.bb(x,v))
    b=lambda x,v,w:ig(x,v)-st(x)
    da=A.coe2(A.rem(dt(X,A.VT,A.WT),A.T))
    assert dt(Y,V,W)==E.zero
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
    bI=b(X,E.zero,E.zero)*I+(b(X,E.one,E.zero)-b(X,E.zero,E.zero))*H
    bI+=(X-2)*(T[0]*da[0]+T[1]*da[1]+T[2]*db)
    R=A.rem(bI-S['dot'](cf,phiI),cube)
    mat=[[(R*X**j%cube).get((k,),E.zero)for j in range(3)]for k in range(3)]
    norm=S['norm_ext'](S['det'](mat,E.one))
    assert R.degree()==2 and norm==(-2*z-5,19*z+12,6-7*z)[i] and norm!=L.zero
    print('actual adjusted-shell cubic residual degree and norm',i,R.degree(),norm)
