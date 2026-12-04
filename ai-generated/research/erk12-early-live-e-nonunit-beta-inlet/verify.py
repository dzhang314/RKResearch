"""Build the four-row nonunit alternative and check every original profile."""
from pathlib import Path
from os import environ
from hashlib import sha256
from importlib.util import spec_from_file_location, module_from_spec

here = Path(__file__).resolve().parent
repo = Path(environ.get('RK_RESEARCH_DIR', here.parent))
src = repo / 'erk12-early-live-e-two-mode-inlet' / 'verify.py'
assert sha256(src.read_bytes()).hexdigest() == '0abf16f1bf2431008329b7adb77d30af5e9d82f69b4dad4be9f336a4c4edfd42'
spec = spec_from_file_location('early_live_e', src)
M = module_from_spec(spec)
spec.loader.exec_module(M)
A = M.A
Q = M.Q
A10, R4, R5, A11, q4 = M.solve()

zero = A()
xs = M.clocks(A11)
x, s, y = map(A, (Q(37,100), Q(61,100), Q(83,100)))
I = [0,6,7,8,9,11,12,13]
cs = [xs[j] for j in I[:5]] + [x,s,y]
assert all(0 not in (c-d).encl() for i,c in enumerate(cs) for d in cs[:i])
assert all(0 not in (1-c).encl() for c in cs)
q = M.lift(14,I,M.rule(cs,3))
q[6] = q[6]/2
q[10] = q[6]
s1 = [b*(c-y) for b,c in zip(q[:-1],xs+[x,s],strict=True)]
s2 = [b*(c-s) for b,c in zip(s1[:-1],xs+[x],strict=True)]

h = xs[2]
U = M.engine(A11)[1](((),)*4)
eps = 2*U[3]+U[4]-3*(2*h)**5
H = [(v-c**5)/eps for c,v in zip(xs,U,strict=True)]
Hx = -M.dot(s2[:-1],H)/s2[-1]
w = A(Q(3,2))
r = xs[8]/h
a = x/h
det = M.LL(w)*M.KK(r,w)-M.LL(r)*M.KK(w,w)
T0 = (M.KK(r,w)*(M.L(a)-Hx)-M.LL(r)*M.K(a,w))/det
T1 = (M.LL(w)*M.K(a,w)-M.KK(w,w)*(M.L(a)-Hx))/det
row = M.grow([[]]*len(A11),a,w,[(7,w,T0),(8,r,T1)])[-1]
A12 = A11+[[h*v for v in row]]
p5 = M.pad([(1-y)*v4-4*v5 for v4,v5 in zip(R4,R5,strict=True)],12)
A13 = A12+[[(p-v)/s1[-1] for p,v in zip(p5,M.adj(A12,s1[:-1]),strict=True)]]
A14 = A13+[[(p-v)/q[-1] for p,v in zip(M.pad(q4,13),M.adj(A13,q[:-1]),strict=True)]]
assert M.clocks(A14)[-3:]==[x,s,y]
assert M.adj(A13,s1)==p5+[zero]
assert M.adj(A14,q)==M.pad(q4,14)
assert all(0 not in v.encl() for v in (eps,det,s2[-1],s1[-1],q[-1],q[6]))

def grow_catalogue():
    M.layers.append({v for t in M.layers[-1] for v in M.graft(t)})

grow_catalogue()
assert M.check(A14,q,3,8)==M.unscaled(A14,q,3,8)==200
q2 = [3*v/(1-c) for v,c in zip(q,M.clocks(A14),strict=True)]
q2 += [M.beta(0,2)-sum(q2,zero)]
assert 0 not in q2[-1].encl()
A15 = A14+[[(p-v)/q2[-1] for p,v in zip(q,M.adj(A14,q2[:-1]),strict=True)]]
assert sum(A15[-1],zero)==1
assert M.adj(A15,q2)==q+[zero]
grow_catalogue()
assert M.check(A15,q2,2,9)==M.unscaled(A15,q2,2,9)==486
print('three new nonunit abscissae and weights:',*[v.encl().str(8) for v in q[-3:]])
print('each repeated early weight:',q[6].encl().str(8))
print('true third Beta on 14 strict rows, 200 original inputs in each recursion')
print('unit stage 15 weight:',q2[-1].encl().str(8))
print('true second Beta on 15 strict rows, 486 original inputs in each recursion')
