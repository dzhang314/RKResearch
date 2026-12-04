from itertools import combinations
from math import comb, lcm
from flint import fmpq, fmpq_poly, fmpz, fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx

p = 4001
R = fmpz_mod_poly_ctx(p)
Xq = fmpq_poly([0, 1])
Kq = {
    7: fmpq_poly([-1, 63, -945, 5775, -17325, 27027, -21021, 6435]) / 6435,
    8: fmpq_poly([1, -80, 1540, -12320, 50050, -112112, 140140, -91520, 24310]) / 24310,
}
def mod(x):
    return int(x.p) * pow(int(x.q), -1, p) % p
K = {j: R([mod(x) for x in f.coeffs()]) for j, f in Kq.items()}
contexts = {}
def roots(P):
    _, fac = P.factor()
    if any(e != 1 for _, e in fac):
        return None
    deg = lcm(*(f.degree() for f, e in fac))
    if deg not in contexts:
        fc = fq_default_ctx(p, deg)
        contexts[deg] = (fc, fq_default_poly_ctx(fc))
    F, FP = contexts[deg]
    rr = [(a, m) for a, m in FP([int(v) for v in P.coeffs()]).roots()]
    assert len(rr) == P.degree() and all(m == 1 for a, m in rr)
    return F, FP, [a for a, m in rr]

def ordinary_hull(F, FP, rr, indices):
    J = FP.one()
    for j in indices:
        J *= FP([-rr[j], F.one()])
    return J

def base_field(a):
    vals = [int(v) for v in a.to_list()]
    assert all(v == 0 for v in vals[1:])
    return vals[0] if vals else 0

def integral_normalized(F, P, a, shift):
    return sum((v * a**j * pow(j+shift, -1, p) for j, v in enumerate(P.coeffs())), F.zero())

def interpolate(xs, ys):
    X = R.gen()
    h, basis = R.zero(), R.one()
    for x, y in zip(xs, ys):
        a = (y-int(h(x))) * pow(int(basis(x)), -1, p) % p
        h += a*basis
        basis *= X-x
    return h


def right_value(F,FP,Jroots,b):
    Q=FP.one()
    for z in Jroots:
        Q*=FP([b-z,1-b])
    return sum((v*pow((k+1)*(k+2),-1,p) for k,v in enumerate(Q.coeffs())),F.zero())

def fixed_radau_right():
    F,FP,rr=roots(K[7])
    counts=[];values=[]
    for d in range(1,6):
        cur=F.one();n=0
        for J in combinations(range(7),d):
            rootsJ=[rr[j] for j in J]
            for i,b in enumerate(rr):
                if i not in J:
                    cur*=right_value(F,FP,rootsJ,b)
                    n+=1
        counts.append(n);values.append(base_field(cur))
    assert counts==[42,105,140,105,42]
    assert values==[1435,509,2058,2231,2809]
    print("fixed Radau right primitives:",counts,values,flush=True)

def norms(P,d,typ):
    Q=roots(P)
    if Q is None:return None
    F,FP,rr=Q
    E=[F.one() for _ in range(3 if typ=="two-left" else 2)]
    for S in combinations(range(8),d):
        selected=[rr[j] for j in S]
        J=ordinary_hull(F,FP,rr,S)
        if typ=="unit-left":
            E[0]*=integral_normalized(F,J,F.one(),2)
        if typ=="zero-pool":
            C=J*FP([int(v) for v in P.coeffs()])
            E[0]*=sum((v*pow(k+1,-1,p) for k,v in enumerate(C.coeffs())),F.zero())
        for i,a in enumerate(rr):
            if i in S:continue
            if typ=="left":
                E[0]*=integral_normalized(F,J,a,2)
            elif typ=="left-mask":
                E[0]*=integral_normalized(F,J,a,2)-a*integral_normalized(F,J,a,3)
            elif typ=="two-left":
                L=integral_normalized(F,J,a,2)
                M=integral_normalized(F,J,a,3)
                E[0]*=L
                E[1]*=M
                E[2]*=L+M
            if typ!="two-left":
                E[1]*=right_value(F,FP,selected,a)
    return [base_field(x) for x in E]

def verify_moving():
    cases=[
        (6,"left",(84,84)), (5,"left",(210,210)), (4,"two-left",(280,280,280)),
        (5,"left-mask",(231,210)), (4,"left-mask",(315,280)), (3,"left-mask",(245,210)),
        (6,"unit-left",(21,84)), (6,"zero-pool",(49,84))]
    for d,typ,degs in cases:
        xs=[];ys=[[] for _ in degs]
        for t in range(p):
            vals=norms(K[8]+t*K[7],d,typ)
            if vals is None:continue
            xs.append(t)
            for i,y in enumerate(vals):ys[i].append(y)
            if len(xs)==max(degs)+1:break
        assert len(xs)==max(degs)+1
        P=[interpolate(xs[:g+1],Y[:g+1]) for Y,g in zip(ys,degs)]
        assert [f.degree() for f in P]==list(degs)
        g=P[0]
        for f in P[1:]:g=g.gcd(f)
        assert g==1
        print("moving Radau",d,typ,"full degrees",degs,"gcd 1",flush=True)

if __name__=="__main__":
    assert fmpz(p).is_prime()
    for j,P in Kq.items():
        assert P.degree()==j and P[j]==1
        for i in range(j):
            assert sum(v/((k+i+1)*(k+i+2)) for k,v in enumerate(P.coeffs()))==0
    fixed_radau_right()
    verify_moving()
