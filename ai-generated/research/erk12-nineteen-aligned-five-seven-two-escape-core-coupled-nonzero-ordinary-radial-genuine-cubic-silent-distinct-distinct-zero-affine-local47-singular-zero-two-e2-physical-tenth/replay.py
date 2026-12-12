from pathlib import Path
from itertools import combinations
from flint import fmpz_mod_poly_ctx
from sympy import Poly,symbols
from hashlib import sha256
base=Path(__file__).resolve().parent.parent
pins=[["erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-zero-two-tangent","021f3c1e2b92d1c71095bd12aa09e3149557c9cf7a5c1b5e6ede0a365e86a9ca"],["erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-generic-finite-scales","7452359a978a0ffa796766fa828603f42c67e7065e08f25fd7b9268b2109e5d9"],["erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-symmetric-regular-f-projection","119adf2f561c9b4b84dd8f04d3d5bcd20b064dcd337bbe7a98138b16cc4a22e2"],["erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-rebate-thirty-two-fourteen-disc","6f76399abc4f32cdacaa390bc27ccf460235adfc5c7a214ca52a4e6d260c001c"]]
for name,w in pins:
 assert sha256((base/name/'SHA256SUMS').read_bytes()).hexdigest()==w
f=base/pins[2][0]/'replay.py'
assert sha256(f.read_bytes()).hexdigest()=='6be3890b982ef39813c6f85e7f6ba8f46c616016dcca4d04a91f224262ed4791'
src=f.read_text().split('\nfrom pathlib import Path',1)[0]
src=src[:src.index('    Rrows=s.init_rows([])',src.index('class Chart:'))]+'    self.u=u\n    return\n'+src[src.index('\n def quo',src.index('class Chart:')):]
old='    assert A!=K.zero and t!=K.zero and r not in (f0(0),f0(2))\n    kappa=s.H0(r)/(3*A*s.f(r))'
assert src.count(old)==1
src=src.replace(old,'    assert A!=K.zero and t==K.zero and r==f0(2)\n    kappa=f0(x10_input)')
S={}
exec(compile(src,str(f),'exec'),S)
K=S['GF'](47)
P=fmpz_mod_poly_ctx(47)
def nf(v,A):
 return P([int(v.get((j,),A.K.zero))for j in range(v.degree()+1)])
expect={21:(28,24,[-1,23,9],-14,[-4,9,-20],(-3,10),[-23,19,10,-13]),24:(8,25,[8,1,1],23,[-4,-7,-20],(-2,8),[22,21,-23,-13])}
for tag in expect:
 kap,bl,tzero,szero,ttwo,der,col=expect[tag]
 A=S['Chart'](K,K.zero,K(2),kap)
 x=A.x
 head=A.init_rows([])
 cut=(x-1)*(x-2)**2*A.Q*A.T
 B=A.quo(S['det'](head,A.R.one),cut)
 print('SLOPE, KAP, physical Q / Q factors, T / T factors',tag,kap,A.Q,nf(A.Q,A).factor(),A.T,nf(A.T,A).factor(),flush=True)
 print('original calibrated ell, k,u, B10, B10 factors',A.ell,A.k,A.u,B,nf(B,A).factor(),flush=True)
 assert B==K(bl)*x*(x-2)
 assert nf(B,A).factor()[1]==[(P.gen(),1),(P.gen()-2,1)]
 for rr, mult in nf(B,A).factor()[1]:
  Qe=Poly.from_dict({(i,):int(c)for i,c in enumerate(rr.coeffs())}, symbols('Y'),domain=K)
  L=S['Ext'](Qe);y=L.generator
  C=S['Chart'](L,L.zero,L(2),kap)
  rows=[[C.quo(r[0],C.x-2),*r[1:-1],C.quo(r[-1],C.x-2)]for r in C.init_rows([])]
  piv=[(I,S['det']([[p(y)for p in rows[i][:-1]]for i in I],L.one))for I in combinations(range(4),3)]
  print('Y factor',rr,'nonzero physical pivots',piv,flush=True)
  assert all(dd!=L.zero for _,dd in piv)
  for I,dd in piv:
   if dd==L.zero:continue
   u=C.solve_rows([rows[i]for i in I],y)
   assert u is not None
   V=u[0]
   W=C.P(y)-C.m(y)*V
   sat=V*V-C.Rr(y)*V-C.qq(y)*W
   nt=C.R(u[2])-C.x*u[1]
   ug=S['pgcd'](nt,C.T)
   assert C.row_check(rows,u,y) and ug==C.R.one
   assert (u,sat)==(list(map(L,tzero)),L(szero)) if y==L.zero else (u,sat)==(list(map(L,ttwo)),L.zero)
   print('initial physical tenth head/scaled tap moments/W, all lower and true square, each old tap scaled unit',u,W,C.row_check(rows,u,y),sat,ug,flush=True)
   if y==L(2) and sat==L.zero:
    assert V==L(-4) and W==L.zero and V-C.k!=L.zero
    vp=-C.square(C.R(V),C.R.one).diff(0)(y)/(V-C.k)
    wv=C.W(C.x,L.one)-C.W(C.x,L.zero)
    wp=C.P.diff(0)(y)-V*C.m.diff(0)(y)-C.m(y)*vp
    D10=[]
    for i in range(3):
       assert C.EE[i](y)+C.FF[i](y)*V==L.zero
       entry=C.EE[i].diff(0)(y)+V*C.FF[i].diff(0)(y)+vp*C.FF[i](y)
       if i==2:entry+=wp-C.W(C.x,V).diff(0)(y)-wv(y)*vp
       D10.append(entry)
    D10.append(15*(V-C.f(y)))
    assert (vp,wp)==tuple(map(L,der)) and D10==list(map(L,col))
    print('paid tenth divided derivatives V, W, exact donor col/δ',vp,wp,D10,flush=True)
    ex=[(y,V,W)]
    r11=[[C.quo(r[0],C.x-2),*r[1:-2],C.R(c),C.quo(r[-1],C.x-2)]for r,c in zip(C.init_rows(ex),D10)]
    H,I=C.head_minor(r11)
    U=C.quo(C.square(H,I),(C.x-1)*C.Q*C.T*(C.x-y))
    assert I.degree()==2 and H.degree()==5 and S['pgcd'](I,U)==C.R.one
    X=C.x
    assert U==(-14*X**4+9*X**3-6*X**2+5 if tag==21 else 5*X**3-13*X**2-4*X+15)
    print('next original I/H degrees, I,H and U11',I.degree(),H.degree(),I,H,U,'gcd',S['pgcd'](I,U),flush=True)
    if U.degree()==4:
       a0=y
       L2=S['Ext'](Poly.from_dict(U.monic().to_dict(),symbols('Z'),domain=L))
       ev=lambda p:sum(L2(v)*L2.generator**j for (j,),v in p.items())
       assert S['norm_ext'](ev(I))==L(9) and U(a0)==L(17)
       print('unit I eleventh norm and U-at-2',S['norm_ext'](ev(I)),U(a0),flush=True)
   break
