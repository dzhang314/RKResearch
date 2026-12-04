"""Check the surviving cubic mode over the pinned two-direction inlet."""
from pathlib import Path
from hashlib import sha256
import runpy

src = Path(__file__).resolve().parents[1] / "erk12-child4-honest-e-two-directions" / "verify.py"
assert sha256(src.read_bytes()).hexdigest() == "b831c1dcd442d3b7c0dce6148bd3e13b77ba652b93e9a735b60063e8a1dadec8"
w = runpy.run_path(str(src))
P, A12, A16, QM, linsols, Z, O, Algebra, Q, scale, e, f, g = (
    w[key] for key in ("P","A12","A16","QM","linsols","Z","O","Algebra","Q","scale","e","f","g")
)

S5=sorted(P.layers[4])
def H(M):
    F,U=P.engine(M);C=P.clocks(M)
    return [[U(t)[i]-C[i]**5 for i in range(len(M))]for t in S5]
G=H(A12);C0=P.clocks(A12)
I=[0,6,7,8,9,10,11]
B=[[v[10]-v[6]for v in G],[v[9]-v[8]for v in G],[v[7]for v in G]]
assert QM(B).rank()==3
a,K=linsols(QM(B),[Z,Z,O]);assert a
P3=list(map(Algebra,[Q(0),Q(1,12),Q(-2,3),Q(1)]))
sc=1/P.val(P3,e)
p=scale(P3,sc)
Kold=[P.dot(a,row)for row in zip(*G)]
assert all(Kold[i]==P.val(p,C0[i])for i in I if i!=11)
Hd=P.nodes([Z,e,f,g])
kappa=Algebra(Q(7,99))
R=P.fun(Hd,3);L=P.fun(p,3);S=120*P.fun(p,6)
assert R!=0 and L!=0
# H(C) = p(C) + Hd(C) * (-L/R + S(1-C)/(kappa R)).
Cc=P.clocks(A16)
T=H(A16)
JJ=I[:-1]+list(range(12,16))
assert all(P.dot(a,[row[i]for row in T])==P.val(p,Cc[i])+P.val(Hd,Cc[i])*(-L/R+S*(1-Cc[i])/(kappa*R))for i in JJ)
cmp=P.fun(p,2)-32*L+360*P.fun(p,6)/kappa
assert cmp==sc*Q(-11,84672) and cmp!=0
assert not cmp.encl().contains(0)
print('exact duplicate-constant cubic H5 mode, resulting scalar discrepancy',cmp.encl().str(14))
print('the rank gain in the two jumps was matched by the growth of the full H5 span')
