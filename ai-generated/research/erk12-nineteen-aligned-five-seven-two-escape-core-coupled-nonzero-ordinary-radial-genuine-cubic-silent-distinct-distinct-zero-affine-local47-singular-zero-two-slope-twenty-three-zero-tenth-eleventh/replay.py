from pathlib import Path
from hashlib import sha256
from contextlib import redirect_stdout
from io import StringIO
base=Path(__file__).resolve().parent.parent
pins=[["erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-zero-two-slope-twenty-three-physical-tenth","419f192c0aa278fc30b82e1e0dd40085b3e950f8bec74c94b5890c7ef55edb49"],["erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-symmetric-regular-f-projection","119adf2f561c9b4b84dd8f04d3d5bcd20b064dcd337bbe7a98138b16cc4a22e2"],["erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-rebate-thirty-two-fourteen-disc","6f76399abc4f32cdacaa390bc27ccf460235adfc5c7a214ca52a4e6d260c001c"]]
for name,w in pins:
 assert sha256((base/name/'SHA256SUMS').read_bytes()).hexdigest()==w
f=base/pins[0][0]/'replay.py'
assert sha256(f.read_bytes()).hexdigest()=='aa60ecf7051bddc8271564dce0c2c100e192a3b4152a2cc84408c028ffee7089'
D={'__file__':str(f)}
with redirect_stdout(StringIO()):
    exec(compile(f.read_text().split('\nfor Y in (K.zero,K(2)):',1)[0],str(f),'exec'),D)
S,K,C,x,rows=(D[k]for k in ('S','K','C','x','rows'))
Y=K.zero
assert Y-K(2)!=K.zero
assert all(v(Y)!=K.zero for v in (x-1,x-2,C.Q,C.T))
v=C.solve_rows(rows[:3],Y)
assert v==list(map(K,(14,1,32))) and C.row_check(rows,v,Y)
V=v[0];W=C.P(Y)-C.m(Y)*V
assert W==K(6) and C.square(C.R(V),C.R.one)(Y)==K.zero
raw=C.init_rows([(Y,V,W)])
rs=[[C.quo(r[0],x-2),*r[1:-1],C.quo(r[-1],x-2)]for r in raw]
assert [r[-2]for r in rs]==list(map(C.R,(22,6,2,3)))
print('physical X10 -> 0 fourth donor column',[r[-2]for r in rs])
H,I=C.head_minor(rs)
assert I==19*x*x+10*x+34 and H==44*x**5+6*x**4+12*x**3+24*x*x+18*x+6
assert I.degree()==2 and H.degree()==5
print('actual compensated lower I/H and degrees',I,H,I.degree(),H.degree())
U=C.quo(C.square(H,I),(x-1)*C.Q*C.T*(x-Y))
assert U==25*x**4+40*x**3+37*x*x+42*x+35 and U.degree()==4
assert tuple(U(K(a))for a in (0,1,2,31))==tuple(map(K,(35,38,0,28)))
assert S['pgcd'](U,I)==C.R.one and S['pgcd'](U,C.T)==C.R.one
assert U.diff(0)(K(2))==K(13) and H(K(2))/I(K(2))==C.k==K(30)
assert C.P(K(2))-C.m(K(2))*C.k==K(20)
print('unit true quartic, U(0),U(1),U(31); no T collision:',U,U(K(0)),U(K(1)),U(K(31)))
print('only earlier residue collision at filled 2, simple root and true lower head/W:',U.diff(0)(K(2)),C.k,K(20))
