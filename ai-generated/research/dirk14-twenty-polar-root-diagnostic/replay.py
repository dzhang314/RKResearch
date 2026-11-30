import json
from chart import B, D, DIM, Mx, ctx, mat, nz, scalar
from pathlib import Path
from flint import arb_poly
ctx.dps=160
HERE=Path(__file__).resolve().parent
ORIENT=(1,-1,-1,-1)
def polarf(q,full=False):
    fs,T4,T3,ys,hs,h3,U,*rest=scalar(q,ORIENT,True,live=False)
    inputs=[D(x,[B(int(i==j)) for i in range(DIM)]) for j,x in enumerate(q)]
    uv=U(inputs[4]/inputs[3])
    rr=[*fs[:4],uv]
    if full:return rr,fs[4].v,T4
    return rr

def certify():
    rec=json.loads((HERE/"pole-box.json").read_text())
    c=[B(v) for v in rec["center"]]
    rad=B(rec["radius"])
    box=[v+B(0,rad.upper()) for v in c]
    fm=polarf(c);fb,delta,T4=polarf(box,True)
    J0=mat(fm);nz(J0.det())
    pre=Mx([[J0[i,j].mid() for j in range(DIM)] for i in range(DIM)]).inv()
    pre=Mx([[pre[i,j].mid() for j in range(DIM)] for i in range(DIM)])
    err=Mx([[int(i==j) for j in range(DIM)] for i in range(DIM)])-pre*mat(fb)
    qnorm=max(sum(abs(err[i,j]).upper() for j in range(DIM)) for i in range(DIM))
    dn=max(abs(v).upper() for v in pre*Mx([[u.v] for u in fm]))
    assert qnorm<B("0.5") and dn<rad/2
    assert B("-0.000000093")<delta<B("-0.000000092")
    print("Common real root of the three quartic moments, selected quartic root and U=0.")
    print("Contraction radius",rec["radius"],"displacement",dn.str(7),"derivative error",qnorm.str(7))
    print("True deflated chronological residual strictly negative:",delta.str(22))
    T=arb_poly([u.v for u in T4.c])
    for i,(l,h) in enumerate([(".065",".070"),(".213",".216"),(".489",".495"),(".827",".831")]):
        a,b=B(l),B(h)
        assert T(a)*T(b)<0
        if i==1:assert box[4]>a and box[4]<b
    print("Four distinct real quartic roots with disjoint strict sign brackets.")
if __name__=="__main__":certify()
