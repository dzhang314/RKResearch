"""The affine D sixth proper clock has incompatible original marked primitives."""
import sys
import sympy as s
mode=sys.argv[1]
assert mode in ("fast","direct")
t=s.Symbol("t")
U4s=[
 [4004,-5291,2244,-341,14],
 [3575,-4895,2145,-335,14],
 [1485,-2145,990,-162,7],
 [165,-255,126,-22,1],
 [240,-402,216,-41,2],
]
Rs=[[46,-43],[162,-151],[77,-71],[26,-23],[9,-7]]
D=s.Poly.from_list([429,-1287,1485,-825,225,-27,1],t).as_expr()
cut=[31*t-28,9*t-7,2*t-1,13*t-4,156*t*t-169*t+28]
fac=[9072,3234,504,1890,10920]
zero=[s.Rational(-127,3432),s.Rational(-428,10725),s.Rational(-32,4455),
      s.Rational(-17,17325),s.Rational(-17,327600)]
J=lambda v:s.Poly(v,t).integrate().as_expr()
def sylv(f,g):
    f,g=s.Poly(f,t),s.Poly(g,t);m,n=f.degree(),g.degree()
    rows=[[0]*i+f.all_coeffs()+[0]*(n-i-1) for i in range(n)]
    rows += [[0]*i+g.all_coeffs()+[0]*(m-i-1) for i in range(m)]
    return s.Matrix(rows).det(method="domain-ge")
for idx,(u,r) in enumerate(zip(U4s,Rs)):
    V=s.expand((t-1)*s.Poly.from_list(u,t).monic().as_expr())
    R=s.Poly.from_list(r,t).as_expr()
    def quotient(a,b):
        if mode=="fast":
            return s.rem(a*s.invert(b,V,t),V,t)
        cols=[s.Poly(s.rem(b*t**i,V,t),t)for i in range(5)]
        M=s.Matrix(5,5,lambda i,j:cols[j].nth(i))
        rhs=s.Poly(s.rem(a,V,t),t)
        ans=M.inv()*s.Matrix([rhs.nth(i)for i in range(5)])
        ret=sum(ans[i]*t**i for i in range(5))
        assert s.rem(b*ret-a,V,t)==0
        return ret
    h=quotient(D,R)
    W=s.expand(h-V*h.subs(t,0)/V.subs(t,0))
    assert W.subs(t,0)==0 and s.rem(R*W-D,V,t)==0
    F0=V-V.subs(t,0)*D
    F1=t*V
    Q0,Q1,QW,QtW=[quotient(R*J(v),D)for v in (F0,F1,W,t*W)]
    assert all(s.degree(v,t)<=2 for v in (Q0,Q1,QW,QtW))
    assert Q1.subs(t,0)==zero[idx] and zero[idx]!=0
    G=t*J(F0)-J(F1); H=J(J(W))
    A0=t*Q0-Q1; AW=t*QW-QtW
    expect=t*t*V*(t-1)**(2 if idx<4 else 1)*cut[idx]/fac[idx]
    assert s.expand(G*AW-H*A0-expect)==0
    prim,rest=s.div(R*G-D*A0,V,t)
    assert rest==0
    if mode=="fast":
        assert s.degree(s.gcd(prim,cut[idx],t),t)==0
    elif idx<4:
        root=-s.Poly(cut[idx],t).nth(0)/s.Poly(cut[idx],t).nth(1)
        assert prim.subs(t,root)!=0
    else:
        assert sylv(prim,cut[idx])!=0
    print(f"sigma {idx-7}: no extra zero and no possible sixth proper clock")
