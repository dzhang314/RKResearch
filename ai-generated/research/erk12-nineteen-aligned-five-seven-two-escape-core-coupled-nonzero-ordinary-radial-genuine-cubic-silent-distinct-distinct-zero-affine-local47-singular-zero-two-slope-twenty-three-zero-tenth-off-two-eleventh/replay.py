from pathlib import Path
from hashlib import sha256
from contextlib import redirect_stdout
from io import StringIO
from sympy import Poly,symbols,cancel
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
print('off-2 actual eleventh residue algebra cubic',C3,flush=True)
time,xx=symbols('t X')
d=time*xx
D5=132*d**5-330*d**4+300*d**3-120*d*d+20*d-1
Psi=132*d**7/7-330*d**6/6+300*d**5/5-120*d**4/4+20*d**3/3-d*d/2
p=cancel((Psi/time**2-xx**2*D5/2)/time)
assert p.is_polynomial(time,xx) and p.subs(time,0)==-10*xx**3/3
L=S['Ext'](Poly.from_dict(C3.monic().to_dict(),symbols('Z'),domain=K))
Z=L.generator
A=S['Chart'](L,L.zero,L(2))
X=A.x
embed=lambda p:A.R.from_dict({(i,):L(c)for (i,),c in p.items()})
I,H,*T=map(embed,(I,H,*tapnums))
assert S['norm_ext'](I(Z))!=K.zero
V11=H(Z)/I(Z)
W11=A.P(Z)-A.m(Z)*V11
om=[(Z-2)*a(Z)/I(Z)for a in T]
Y,V,W=map(L,(0,14,6))
u0,u1=map(L,(-2,30))

def psi_paid(x):
    return -10*x**3/3

def features(x,v,w):
    return [x**j*v for j in range(5)]+[x**j*w for j in range(3)]+[psi_paid(x)]

G=A.old_data_scalar(features,physical=True)
G.extend(map(list,zip(*[A.coe2(A.rem(a,A.T)) for a in features(X,A.VT,A.WT)])))
G.extend((features(Y,V,W),features(Z,V11,W11)))
det=S['det'](G,L.one)
gn=S['norm_ext'](det)
print('actual divided-harmonic grade-seven determinant norm',gn,flush=True)
assert gn==K(38)

# The full unlinked quartic applies after the genuine zero newest tap.
mono=embed(U.monic())
q=A.quo(A.quo(mono,X-Z),X-2)
assert q.degree()==2
Z_w=I*A.P-A.m*H
phiI=[X**j*H for j in range(5)]+[X**j*Z_w for j in range(3)]+[psi_paid(X)*I]
fits=[]
for i,Tk in enumerate((lambda x,v,w:x**6,lambda x,v,w:x**3*v,lambda x,v,w:x*w)):
    fit0=A.fit0(Tk)
    ig=lambda x,v,ff=fit0:S['dot'](ff,A.gg(x,v))
    st=lambda x,j=i:x**7/7 if j==0 else x*0
    dt=lambda x,v,w:Tk(x,v,w)-S['dot'](fit0,A.bb(x,v))
    b=lambda x,v,w,f=ig,g=st:f(x,v)-g(x)
    da=A.coe2(A.rem(dt(X,A.VT,A.WT),A.T))
    db=dt(Y,V,W)
    rhs=A.old_data_scalar(b,physical=True)
    rhs.extend(A.coe2(A.rem(b(X,A.VT,A.WT),A.T)))
    rhs.extend((b(Y,V,W)+da[0]*u0+da[1]*u1,
                b(Z,V11,W11)+da[0]*om[0]+da[1]*om[1]+db*om[2]))
    cf=S['solve'](G,rhs,L.one)
    if cf is None:
       cf=[]
       for j in range(9):
          m=[a[:]for a in G]
          for k in range(9):m[k][j]=rhs[k]
          cf.append(S['det'](m,L.one)/det)
    assert [S['dot'](row,cf)for row in G]==rhs
    bI=b(X,L.zero,L.zero)*I+(b(X,L.one,L.zero)-b(X,L.zero,L.zero))*H
    bI+=(X-2)*(T[0]*da[0]+T[1]*da[1]+T[2]*db)
    e=bI-S['dot'](cf,phiI)
    assert e(L(2))==L.zero
    R=A.rem(e,q)
    mat=[[(R*X**j%q).get((k,),L.zero)for j in range(2)]for k in range(2)]
    norm=S['norm_ext'](S['det'](mat,L.one))
    assert R.degree()==1 and norm==K((35,30,30)[i])
    print('noncolliding physical X12 residual degree/norm',i,R.degree(),norm,flush=True)
    fits.append((cf,b,da,db))

# Separate actual near-2 twelfth residual divided by its nonzero X12-2.
Y=L(2);V=A.k;W=A.P(Y)-A.m(Y)*V
assert I(Y)!=L.zero and H(Y)/I(Y)==V and V+4!=L.zero
vp=-A.square(A.R(V),A.R.one).diff(0)(Y)/(V+4)
wp=A.P.diff(0)(Y)-A.m.diff(0)(Y)*V-A.m(Y)*vp
ll=[a(Y)/I(Y)for a in T]
assert (vp,wp,ll)==(L(12),L(23),list(map(L,(5,23,0))))
print('near-2 actual divided V,W and three unweighted tap rates',vp,wp,ll,flush=True)
def diff(f):
    a=A.R(f(X,V,W))
    b=A.R(f(X,L.one,L.zero))-A.R(f(X,L.zero,L.zero))
    c=A.R(f(X,L.zero,L.one))-A.R(f(X,L.zero,L.zero))
    return a.diff(0)(Y)+vp*b(Y)+wp*c(Y)
df=[diff(lambda x,v,w,j=j:features(x,v,w)[j])for j in range(9)]
for i,(cf,b,da,db) in enumerate(fits):
    assert b(Y,V,W)==S['dot'](cf,features(Y,V,W))
    r=diff(b)+da[0]*ll[0]+da[1]*ll[1]+db*ll[2]-S['dot'](cf,df)
    norm=S['norm_ext'](r)
    assert norm==K((31,26,26)[i])
    print('near-2 physical divided X12 residual, value and norm',i,r,norm,flush=True)
