"""Exact two-extra and uninterrupted-five dispatch for the rank-three projected bank."""
from pathlib import Path
from hashlib import sha256
from os import environ,pathsep
from functools import reduce
import sys
mode=sys.argv[1]
assert mode in ("standard","direct")
name="dirk14-width-twenty-marked-full-eleven-m4-corefree-live-rank-three-zero-base-chronology"
digest="68f65f19a2ea3b8bcb1ab78354ea33e4c78266545f379b7360e448d905e488b8"
here=Path(__file__).resolve().parent
roots=environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(pathsep)
parent=next(Path(r)/name for r in roots if (Path(r)/name/"SHA256SUMS").is_file()
            and sha256((Path(r)/name/"SHA256SUMS").read_bytes()).hexdigest()==digest)
source=(parent/"checks.py").read_text()
prefix,sep,tail=source.partition("\nfor live in (False,True):\n")
assert sep and "ideal_unit(" in tail
ns={"__name__":"pinned_residual_constructor","__file__":str(parent/"checks.py")}
exec(compile(prefix,str(parent/"checks.py"),"exec"),ns)
S,A,M,s,x,z=[ns[k] for k in ("S","A","M","s","x","z")]
mesh,ideal_unit=ns["mesh"],ns["ideal_unit"]
eq=lambda a,b=0:S.cancel(a-b)==0
def J(p):
    if mode=="standard": return p.integrate()
    return S.Poly(S.integrate(p.as_expr(),(x,0,x)),x,domain=p.domain)
def sylv(f,g):
    m,n=f.degree(),g.degree()
    rows=[[0]*i+f.all_coeffs()+[0]*(n-i-1) for i in range(n)]
    rows += [[0]*i+g.all_coeffs()+[0]*(m-i-1) for i in range(m)]
    return S.Matrix(rows).det(method="domain-ge")

P0,X0,o0,U0,V0,N0,W0,_=mesh(True)
P=lambda q:S.Poly(q,x,domain=S.QQ.frac_field(A,M))
X=P(x);o=P(1)
U,V,N,W=[P(q.as_expr().subs(s,-1)) for q in (U0,V0,N0,W0)]
assert eq(U.eval(0),-(5*A+M-60)/840)
R=lambda p:(N*J(p).exquo(X))%V
f=X*V;m=(X-o)*W
rf,qf,rm,qm=[R(p) for p in (f,X*f,m,X*m)]
assert J(f).eval(1)==J(X*f).eval(1)==J(X*m).eval(1)==0
guard=A*M*(x-1)*(5*A+M-60)*S.fraction(S.cancel(U.eval(1)))[0]
ideal_unit([p.as_expr() for p in (rf,qf,X*rm-qm)],guard,[A,M,x])
print("After live own-fifth copy: second zero-base root ideal is [1]")

P0,X0,o0,U0,V0,N0,W0,_=mesh(False)
P=lambda q:S.Poly(q,x,domain=S.QQ.frac_field(A))
X=P(x);o=P(1)
U,V,N,W=[P(q.as_expr().subs(M,-3)) for q in (U0,V0,N0,W0)]
R=lambda p:(N*J(p).exquo(X))%U
f=X*V;rf=R(f);B=X*R(W)-R(X*W)
assert rf.degree()==B.degree()==2
ans=rf.resultant(B) if mode=="standard" else sylv(rf,B)
assert eq(ans,A**2*(4*A-5)**2/609892416000000)
assert U.eval(0).subs(A,S.Rational(5,4))==0
print("Visible pre-fifth mixed pair, M=-3: no further extra by guarded resultant")

r,a=S.symbols("r a")
Dexpr=1-27*x+225*x**2-825*x**3+1485*x**4-1287*x**5+429*x**6
def inverse(q,U):
    if mode=="standard":
        return q.invert(U)
    P=lambda p:S.Poly(p,x,domain=U.domain); n=U.degree()
    cols=[(q*P(x**i)).rem(U) for i in range(n)]
    mat=S.Matrix(n,n,lambda i,j:cols[j].nth(i))
    v=mat.inv()*S.Matrix([1]+[0]*(n-1))
    out=P(sum(v[i]*x**i for i in range(n)))
    assert (q*out).rem(U)==P(1)
    return out
Rexpect=[
  99*(13*x-9),198*(7*x-6),S.Rational(858,7)*(12*x-11),
  S.Rational(429,10)*(29*x-27),
]
for sv in range(5,10):
    si=S.Integer(sv)
    P=lambda p:S.Poly(p,x,domain=S.QQ.frac_field(a,r))
    X=P(x);o=P(1);D=P(Dexpr)
    U=P(x**4-20*x**3/(si+5)+120*x**2/((si+5)*(si+4))
        -240*x/((si+5)*(si+4)*(si+3))+120/((si+5)*(si+4)*(si+3)*(si+2)))
    V=(X-o)*U
    F=((X-o)*U.diff()+U.mul_ground(si-4)).mul_ground(1/(6*si))
    G=X*X*F
    assert J(X*U)==G
    R1=(D*inverse(X*F,V)).rem(V)
    if sv==5:
        assert R1.degree()==4
        print("Two extras before fifth: s=5 fails fixed terminal profile")
        continue
    assert R1==P(Rexpect[sv-6]) and R1.degree()==1
    root=-R1.nth(0)/R1.nth(1)
    assert D.eval(root)!=0
    H3=U.div(X-P(a))[0]
    for typ in ("origin","residual"):
        inv=(inverse(G,U)*(X-P(r))).rem(U) if typ=="origin" else inverse(X*F,U)
        vals=[(J(q)*inv).rem(U) for q in (X*H3,X*X*H3)]
        eqs=[U.eval(a)]
        for val in vals:
            for deg in (2,3):
                num,den=S.fraction(S.cancel(val.nth(deg)))
                assert S.Poly(den,a,r).total_degree()==0
                eqs.append(num)
        assert list(S.groebner(eqs,a,r,order="grevlex",domain=S.QQ))==[1]
    den=(X-P(r)); Hinv=inverse(den,U)
    pw=[X*((F*X**j)*Hinv).rem(U) for j in (0,1)]
    U_r=S.Poly(U.eval(r),r,domain=S.QQ)
    for typ in ("origin","residual"):
        inv=(inverse(G,U)*(X-P(r))).rem(U) if typ=="origin" else inverse(X*F,U)
        qa=[(J(q)*inv).rem(U) for q in pw]
        qb=[(J(X*q)*inv).rem(U) for q in pw]
        L=S.Matrix([[q.nth(2)for q in qa],[q.nth(3)for q in qa],[q.nth(3)for q in qb]])
        mins=[]
        for i,j in ((0,1),(0,2),(1,2)):
            num,den=S.fraction(S.cancel(L[[i,j],:].det()))
            for fac,_ in S.factor_list(S.Poly(den,r,domain=S.QQ))[1]:
                assert U_r.rem(fac).is_zero
            mins.append(S.Poly(num,r,domain=S.QQ))
        gcd=reduce(S.gcd,mins).monic()
        assert gcd==S.Poly((r-1)**(2 if typ=="origin" else 1),r,domain=S.QQ)
    print(f"Two extras before fifth: s={sv} clean-root, early-role and late-visible gates exclude")
