from pathlib import Path
from hashlib import sha256
from sympy import Poly, symbols, cancel
base=Path(__file__).resolve().parent.parent
pins=[["erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-zero-two-e2-physical-tenth","27c6d2afaed5426e731915d4c990d1683ae8444aaf8aec6a0ad95b1e6491d9fd"],["erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-symmetric-regular-f-projection","119adf2f561c9b4b84dd8f04d3d5bcd20b064dcd337bbe7a98138b16cc4a22e2"],["erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-rebate-thirty-two-fourteen-disc","6f76399abc4f32cdacaa390bc27ccf460235adfc5c7a214ca52a4e6d260c001c"],["erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-twelfth-hermite","ffe23d6f307d5e6c7b054919327d576a3b4ef99b567d1df1555a8ae23c2f795e"],["erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-zero-two-e2-slope-twenty-one-complete","205512f66d29710c45ca18e73220478605c912f834864bd32455462cf67b3b8b"]]
for name,dig in pins:
 assert sha256((base/name/'SHA256SUMS').read_bytes()).hexdigest()==dig
f=base/pins[0][0]/'replay.py'
assert sha256(f.read_bytes()).hexdigest()=='640a37a39c9a7ac4a1c29c4b80fc4e055ff58b99fdab47b8109b10aa2168e269'
A0={'__file__':str(f)}
exec(compile(f.read_text().split('\nexpect={',1)[0],str(f),'exec'),A0)
S,K,nf=A0['S'],A0['K'],A0['nf']

time,coord=symbols('T X')
d=time*coord
D5=132*d**5-330*d**4+300*d**3-120*d*d+20*d-1
Psi=132*d**7/7-330*d**6/6+300*d**5/5-120*d**4/4+20*d**3/3-d*d/2
primePsi=cancel((Psi/time**2-coord**2*D5/2)/time)
assert primePsi.is_polynomial(time,coord) and primePsi.subs(time,0)==-10*coord**3/3
# Only slope 24, and only integral actual X11.
C=S['Chart'](K,K.zero,K(2),8)
x=C.x
Y=K(2);V=K(-4);W=K.zero
vp=K(-2);wp=K(8);vdelta=[K(q)for q in (22,21,-23,-13)]
assert C.k==K(7)
assert vp==-C.square(C.R(V),C.R.one).diff(0)(Y)/(V-C.k)
assert wp==C.P.diff(0)(Y)-V*C.m.diff(0)(Y)-C.m(Y)*vp
r11=[[C.quo(r[0],x-2),*r[1:-2],C.R(d),C.quo(r[-1],x-2)]for r,d in zip(C.init_rows([(Y,V,W)]),vdelta)]
I=S['det']([a[:-1]for a in r11],C.R.one)
nums=[]
for j in range(4):
 cols=[a[:-1]for a in r11]
 for i in range(4):cols[i][j]=-r11[i][-1]
 nums.append(S['det'](cols,C.R.one))
H,*tapnums=nums
U=C.quo(C.square(H,I),(x-1)*C.Q*C.T*(x-2))
assert U==5*x**3-13*x**2-4*x+15 and S['pgcd'](U,I)==C.R.one
print('physical slope-24 integral-eleventh cubic factorization',nf(U,C).factor(),flush=True)

L=S['Ext'](Poly.from_dict(U.monic().to_dict(),symbols('Z'),domain=K))
Z=L.generator
A=S['Chart'](L,L.zero,L(2),8)
X=A.x
embed=lambda p:A.R.from_dict({(i,):L(v)for (i,),v in p.items()})
I,H,*T=map(embed,(I,H,*tapnums))
assert S['norm_ext'](I(Z))!=K.zero
V11=H(Z)/I(Z)
W11=A.P(Z)-A.m(Z)*V11
om=[(Z-2)*a(Z)/I(Z)for a in T]
Y,V,W,vp,wp=map(L,(2,-4,0,-2,8))
u0,u1=map(L,(-7,-20))

def psi_paid(x):
    # Reduction of [Psi(t*x)/t^2- x^2*D5(t*x)/2]/t, exact in t.
    return -10*x**3/3

def features(x,v,w):
    return [x**j*v for j in range(5)]+[x**j*w for j in range(3)]+[psi_paid(x)]

def diff10(f):
    a=A.R(f(X,V,W))
    b=A.R(f(X,L.one,L.zero))-A.R(f(X,L.zero,L.zero))
    c=A.R(f(X,L.zero,L.one))-A.R(f(X,L.zero,L.zero))
    return a.diff(0)(Y)+vp*b(Y)+wp*c(Y)

G=A.old_data_scalar(features,physical=True)
G.extend(map(list,zip(*[A.coe2(A.rem(a,A.T)) for a in features(X,A.VT,A.WT)])))
G.append([diff10(lambda x,v,w,j=j:features(x,v,w)[j])for j in range(9)])
G.append(features(Z,V11,W11))
det=S['det'](G,L.one)
gn=S['norm_ext'](det)
print('actual grade-seven determinant norm with tenth difference and paid Psi column',gn,flush=True)
assert gn==K(16)

mono=embed(U.monic())
cube=A.quo(mono,X-Z)
assert cube.degree()==2 and mono(Z)==L.zero
print('finite twelfth uses degree-two residue quotient; pole twelfth kept separate',flush=True)
assert H.get((5,),L.zero)/I.get((2,),L.zero)==L(25)
assert -A.m.get((2,),L.zero)*L(25)==L(35)
Z_w=I*A.P-A.m*H
phiI=[X**j*H for j in range(5)]+[X**j*Z_w for j in range(3)]+[psi_paid(X)*I]
resids=[];poles=[]
for i,Tk in enumerate((lambda x,v,w:x**6,lambda x,v,w:x**3*v,lambda x,v,w:x*w)):
    fit0=A.fit0(Tk)
    ig=lambda x,v:S['dot'](fit0,A.gg(x,v))
    st=lambda x:x**7/7 if i==0 else x*0
    dt=lambda x,v,w:Tk(x,v,w)-S['dot'](fit0,A.bb(x,v))
    b=lambda x,v,w:ig(x,v)-st(x)
    da=A.coe2(A.rem(dt(X,A.VT,A.WT),A.T))
    assert dt(Y,V,W)==L.zero
    db=diff10(dt)
    rhs=A.old_data_scalar(b,physical=True)
    rhs.extend(A.coe2(A.rem(b(X,A.VT,A.WT),A.T)))
    rhs.extend((diff10(b)+da[0]*u0+da[1]*u1,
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
    R=A.rem(bI-S['dot'](cf,phiI),cube)
    resids.append(R)
    mat=[[(R*X**j%cube).get((k,),L.zero)for j in range(2)]for k in range(2)]
    norm=S['norm_ext'](S['det'](mat,L.one))
    assert R.degree()==1 and norm==K((41,29,20)[i])
    print('actual finite-X12 residual in residue quadratic, degree and norm',i,R.degree(),norm,flush=True)
    lead=(-L.one/7 if i==0 else L.zero)-(cf[4]*25+cf[7]*35)
    poles.append(lead)
    assert S['norm_ext'](lead)==K((29,19,1)[i])
    print('actual pole-X12 residual after division by X^7, value and norm',i,lead,S['norm_ext'](lead),flush=True)
mR=A.rem(sum(resids,A.R.zero),cube)
mat=[[(mR*X**j%cube).get((i,),L.zero)for j in range(2)]for i in range(2)]
print('fixed sum of three finite residuals norm',S['norm_ext'](S['det'](mat,L.one)),flush=True)
print('fixed sum of three pole residuals norm',S['norm_ext'](sum(poles,L.zero)),flush=True)
