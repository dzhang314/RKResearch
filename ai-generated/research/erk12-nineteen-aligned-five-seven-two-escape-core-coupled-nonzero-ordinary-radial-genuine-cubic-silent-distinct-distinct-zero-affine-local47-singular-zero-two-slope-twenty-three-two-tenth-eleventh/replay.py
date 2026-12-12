from pathlib import Path
from hashlib import sha256
from contextlib import redirect_stdout
from io import StringIO
base=Path(__file__).resolve().parent.parent
pins=[["erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-zero-two-slope-twenty-three-physical-tenth","419f192c0aa278fc30b82e1e0dd40085b3e950f8bec74c94b5890c7ef55edb49"],["erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-symmetric-regular-f-projection","119adf2f561c9b4b84dd8f04d3d5bcd20b064dcd337bbe7a98138b16cc4a22e2"],["erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-rebate-thirty-two-fourteen-disc","6f76399abc4f32cdacaa390bc27ccf460235adfc5c7a214ca52a4e6d260c001c"],["erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-zero-two-e3-quadratic-physical-tenth","6f463cac397cc79eb56db98b689abcc616e46266b8806e767b40bc9bb265bde4"]]
for name,w in pins:
 assert sha256((base/name/'SHA256SUMS').read_bytes()).hexdigest()==w
f=base/pins[0][0]/'replay.py'
assert sha256(f.read_bytes()).hexdigest()=='aa60ecf7051bddc8271564dce0c2c100e192a3b4152a2cc84408c028ffee7089'
D={'__file__':str(f)}
with redirect_stdout(StringIO()):
    exec(compile(f.read_text().split('\nfor Y in (K.zero,K(2)):',1)[0],str(f),'exec'),D)
S,K,C,x,rows=(D[k]for k in ('S','K','C','x','rows'))
Y=K(2)
v=C.solve_rows(rows[:3],Y)
assert v==list(map(K,(30,5,23))) and C.row_check(rows,v,Y)
V=v[0];W=C.P(Y)-C.m(Y)*V
assert (V,W)==(C.k,K(20)) and V+4!=K.zero and C.square(C.R(V),C.R.one)(Y)==K.zero
col=[]
for j in range(3):
    assert C.EE[j](Y)==C.FF[j](Y)==K.zero
    c=(C.quo(C.EE[j],x-2)+C.quo(C.FF[j],x-2)*V)(Y)
    if j==2:
        c+=(C.N(Y)-C.D(Y)*V)/12
    col.append(c)
col.append(15*(V-C.f(Y)))
raw=C.init_rows([(Y,V,W)])
assert all(r[-2]==C.R.zero for r in raw)
rs=[[C.quo(r[0],x-2),*r[1:-2],C.R(c),C.quo(r[-1],x-2)]for r,c in zip(raw,col)]
print('actual alternate-anchor tenth column divided by its own delta',col,flush=True)
H,I=C.head_minor(rs)
print('actual compensated lower I/H and degrees',I,H,I.degree(),H.degree(),flush=True)
U=C.quo(C.square(H,I),(x-1)*C.Q*C.T*(x-Y))
print('true deflated lower quartic reduction, degree',U,U.degree(),flush=True)
vals=[U(K(a))for a in (0,1,2,31)]
gI=S['pgcd'](U,I)
gT=S['pgcd'](U,C.T)
gs=S['pgcd'](U,U.diff(0))
print('U(0),U(1),U(2),U(31); gcd with I and T and derivative', vals,gI,gT,gs,flush=True)
assert col==list(map(K,(46,31,43,27)))
assert I==30*x*x+6*x+22 and H==26*x**5+32*x**4+20*x**3+40*x*x+8*x+26
assert U==39*x**4+42*x**3+3*x*x+15*x
assert (I.degree(),H.degree(),U.degree())==(2,5,4)
assert vals==list(map(K,(0,5,15,43))) and gI==gT==gs==C.R.one
print('unit leaders and actual integral lower solution',flush=True)
Y=K.zero
vv=H(Y)/I(Y)
ww=C.P(Y)-C.m(Y)*vv
p=C.solve_rows(rows[:3],Y)
assert p==list(map(K,(14,1,32))) and C.row_check(rows,p,Y)
assert (vv,ww)==(K(14),K(6)) and C.row_check(rs,[*p,K.zero],Y)
assert U.diff(0)(Y)==K(15)
print('retain simple residue 0: actual V,W and scaled old and newest taps',vv,ww,[*p[1:],K.zero],flush=True)
