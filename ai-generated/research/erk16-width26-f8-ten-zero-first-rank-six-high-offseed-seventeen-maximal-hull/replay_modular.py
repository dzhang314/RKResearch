from itertools import combinations
from math import comb, lcm
from flint import fmpq, fmpq_poly, fmpz, fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx

p = 4001
R = fmpz_mod_poly_ctx(p)
Xq = fmpq_poly([0, 1])
Kq = {
    6: fmpq_poly([1, -27, 225, -825, 1485, -1287, 429]) / 429,
    7: fmpq_poly([-1, 35, -385, 1925, -5005, 7007, -5005, 1430]) / 1430,
}
def mod(x):
    return int(x.p)*pow(int(x.q),-1,p) % p
K = {j: R([mod(x) for x in f.coeffs()]) for j,f in Kq.items()}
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


def interpolate(xs,ys):
    X=R.gen()
    h,basis=R.zero(),R.one()
    for x,y in zip(xs,ys):
        a=(y-int(h(x)))*pow(int(basis(x)),-1,p)%p
        h+=a*basis
        basis*=X-x
    return h


def eval_norm(P,d,e,kind):
  ans=roots(P)
  if ans is None:return None
  F,FP,rr=ans
  U,V=F.one(),F.one()
  G=FP([int(q) for q in P.coeffs()])
  for S in combinations(range(7),d):
    J=ordinary_hull(F,FP,rr,S)
    if kind=="unit-pool":
      Y=G*J
      U*=sum((y*pow(j+e+2,-1,p) for j,y in enumerate(Y.coeffs())),F.zero())
    for i,a in enumerate(rr):
      if i in S:continue
      if kind=="ordinary":
        U*=integral_normalized(F,J,a,e+2)
      H=FP([a,1-a])**e
      for j in S:H*=FP([a-rr[j],1-a])
      W=sum((v*pow((j+1)*(j+2),-1,p) for j,v in enumerate(H.coeffs())),F.zero())
      V*=W
  return [base_field(U),base_field(V)]
assert fmpz(p).is_prime()
for j,Q in Kq.items():
    assert Q.degree()==j and Q[j]==1
    for k in range(j):
        assert sum(v/((i+k+2)*(i+k+3)) for i,v in enumerate(Q.coeffs()))==0
for kind in ("ordinary","unit-pool"):
 for e in range(2):
    for d in (range(1,6) if e==0 else range(5)):
      D0=2*d*comb(6,d) if kind=="ordinary" else comb(7,d)+(comb(6,d-1) if d else 0)
      D1=(2*d+e)*comb(6,d)
      xs=[];Y=[[],[]]
      for t in range(p):
        Z=eval_norm(K[7]+t*K[6],d,e,kind)
        if Z is None:continue
        xs.append(t)
        for j,z in enumerate(Z):Y[j].append(z)
        if len(xs)==max(D0,D1)+1:break
      assert len(xs)==max(D0,D1)+1
      A=interpolate(xs[:D0+1],Y[0][:D0+1]); B=interpolate(xs[:D1+1],Y[1][:D1+1])
      assert (A.degree(),B.degree())==(D0,D1) and A.gcd(B)==1
      print(kind,e,d,'full degrees',(D0,D1),'gcd 1',flush=True)
