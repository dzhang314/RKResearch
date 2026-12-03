"""Exact signed enclosure of the original one-variable old F12 contact."""
from fractions import Fraction as Q
from flint import arb, fmpq, ctx
from geometry import *
ctx.prec=1880
Z,O=arb(0),arb(1)
def A(x):
    v=Q(x);return arb(fmpq(v.numerator,v.denominator))
def nz(x):
    assert 0 not in x,x
    return x
def zr(x):
    assert 0 in x and x.rad()<A("1e-98"),x
def rat_root(p,l,r,n=935):
    assert l<r
    lo,hi=Q(l),Q(r)
    if all(isinstance(v,Q)for v in p):
        zero=lambda x:val(p,x)
    else:
        zero=lambda x:val(p,A(x))
    a,b=zero(lo),zero(hi)
    assert a*b<0,(l,r,a,b)
    for _ in range(n):
        mid=(lo+hi)/2
        v=zero(mid)
        if type(v) is arb and 0 in v:break
        assert v
        if a*v>0:lo=mid
        else:hi=mid
    out=A(lo).union(A(hi))
    nz(val([A(x) if isinstance(x,Q) else x for x in derivative(p)],out))
    return out
J5=list(map(Q,("-1/132","5/33","-10/11","25/11","-5/2","1")))
def scalar_zero(func,lo,hi):
    lo,hi=Q(lo),Q(hi)
    a,b=func(A(lo)),func(A(hi))
    assert a*b<0,(lo,hi,a,b)
    for _ in range(790):
        mid=(lo+hi)/2
        v=func(A(mid))
        if 0 in v:break
        if a*v>0:lo=mid
        else:hi=mid
    out=A(lo).union(A(hi))
    assert out.rad()<A("1e-118")
    return out
CLOCK_BR=((".08488",".08490"),(".26557",".26558"),None,
          (".73442",".73443"),(".91510",".91512"))
PERM=(3,4,1,2,0)
TH_BR=("6.56042","6.56044")
QUARTIC_BR=((".11272",".11274"),(".31820",".31822"),(".61791",".61794"),(".84858",".84861"))
def root(emit=False):
    qq=[rat_root(J5,*br)if br is not None else O/2 for br in CLOCK_BR]
    nodes=[qq[i]for i in PERM]
    D=init(nodes)
    for v in D["HL"][3:]:nz(v)
    nz(det3(D["Pt"]))
    sr=nodes[1]/nodes[0]
    def value(t):
        F,B,v,w=guards(t)
        g=[val(P,F)-w*val(P,B) for P in D["Ps"]]
        return paid(D,g)[0]
    t=scalar_zero(value,*TH_BR)
    G=theta_gate(D)
    nz(val(derivative(G),t))
    zr(val(G,t))
    F,B,q,w=guards(t)
    nz(q);nz(q-2);nz(F-1)
    Lam=[val(P,F)-w*val(P,B)for P in D["Ps"]]
    v,M=paid(D,Lam);zr(v)
    Q4,Ms,A0=quartic(D,M)
    nz(A0);nz(det3([Lam,D["Fx"],D["Fy"]]))
    for s,c in zip(Ms,nodes,strict=True):nz(s);nz(val(Q4,c))
    qr=[rat_root(Q4,*b,725)for b in QUARTIC_BR]
    if emit:
        print("outward sign isolations of five distinct Jacobi clocks, original theta and four simple Q4 roots")
        print("theta",t.str(21),"actual response determinant",det3([Lam,D["Fx"],D["Fy"]]).str(18))
        print("old clocks",*[v.str(15)for v in nodes],"four Q4 roots",*[v.str(15)for v in qr])
        print("monic normalization and all five projected nodal weights live",A0.str(17),min(abs(a).lower()for a in Ms).str(10))
    return D,t,Lam,Q4,Ms,qr
if __name__=="__main__":root(True)
