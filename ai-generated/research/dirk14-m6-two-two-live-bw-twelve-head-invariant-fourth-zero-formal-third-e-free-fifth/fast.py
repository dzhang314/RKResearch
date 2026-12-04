from flint import fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx
from fixed import *
C0=fmpz_mod_poly_ctx(P)
def sets(K,C,A):
    X=C.gen()
    A=K(A)
    Q=X**2-6*A*X/5+3*A*A/10
    L=X**2*(X-A)*(5*X-3*A)/20
    H=4*ev(P0,A)/A**4 - 4*ev(P1,A)*X/(3*A**5)
    F,r=C(D).divmod(X-A)
    assert not r
    W,r=(L*H-F).divmod(Q)
    assert not r
    E=(8*X-7*A)*W**2+2*X*(X-A)**2*W*H-X**3*(X-A)**2*H**2
    return X,Q,L,H,F,E

def site(A,consts):
    S=fq_default_ctx(modulus=C0(consts))
    u=S.gen();K=fq_default_poly_ctx(S)
    X,Q,L,H,F,_E=sets(S,K,A)
    a=S(A)
    p4=X*(X-a)*Q; p5=(X-u)*p4
    I=lambda p:K([S(0)]+[c/(i+1) for i,c in enumerate(p.coeffs())])
    assert all((u,u-a,Q(u),H(u),F(u),p4(u)))
    Bu=-F(u)/H(u);S3=L(u)+Bu
    assert S3 and S3+p4(u)
    w=S3/p4(u); delta=(u-a)*S3/(S3+p4(u))
    g,c1,c2=L.xgcd(Q);assert g.degree()==0
    qfit=((I(p5)*c1)%Q)/g[0]
    chi=qfit+Q*(I(p5)(u)*H(u)/F(u)-qfit(u))/Q(u)
    alpha=(8*X-7*a)/5
    J=L*H-F;J4=I(p4)*H-alpha*F; E=I(p5)*H-chi*F
    assert E(a) and chi(S(0))
    R3=((X-a)*J-(1+w)*J4)*H*p5 - E*(J-w*p4*H)
    R4=(X-u-delta)*(J4*p5-E*p4)*H-E*J4-delta**2*u*(u-a)*Q*F*H*p5/Bu
    out=Q**2*(X-u)**2
    a3,r3=R3.divmod(out);a4,r4=R4.divmod(out)
    assert not r3 and not r4
    assert (a3.degree(),a4.degree())==(6,7) and a3.gcd(a4).degree()==0

assert C0(D).degree()==6
assert {(-int(f[0]))%P for f,e in C0(D).factor()[1] if f.degree()==e==1}==set(FAC)
for A,fs in FAC.items():
    C=fq_default_ctx(modulus=C0([0,1])); S=fq_default_poly_ctx(C)
    E=sets(C,S,A)[-1]
    assert E.degree()==7
    V=C0([int(c) for c in E.coeffs()])
    facts=V.factor()[1]
    assert all(e==1 for _,e in facts)
    assert {tuple(map(int,f.coeffs())) for f,e in facts}=={tuple(f) for f in fs}
    for f in fs:site(A,f)
show()
