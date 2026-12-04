from flint import fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx
from data import *
C=fmpz_mod_poly_ctx(P)
def compare(poly,factors):
    f=C(poly); lead=f.leading_coefficient()
    assert lead!=0 and f.degree()==len(poly)-1
    ff=f.factor()[1]
    assert all(e==1 for r,e in ff) and {tuple(map(int,r.coeffs())) for r,e in ff}=={tuple(r) for r in factors}
def run(f,setup):
    K=fq_default_ctx(modulus=C(f))
    S=fq_default_poly_ctx(K)
    def decision(a,b):
        U,V=S(a),S(b); assert max(U.degree(),V.degree())==5 and U.gcd(V).degree()==0
    search_at(K,setup(K,K.gen()),decision)
poly12_identity()
compare(DCO,[[(-a)%P,1] for a in AR])
compare(H3,[[(-x)%P,1] for x,_ in RAW14])
for x,fs in RAW14:
    compare(quadratic(x),fs)
    for f in fs:run(f,lambda K,u:nodes14(K,x,u))
compare(RCO,RAW13)
for f in RAW13:run(f,nodes13)
show()
