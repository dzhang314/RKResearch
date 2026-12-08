"""A direct exact determinant for two arbitrary early extras in the rank-three bank."""
import sys
import sympy as S

mode=sys.argv[1]
assert mode in ("standard","direct")
x,u,v=S.symbols("x u v")
for n in range(6,10):
    s=S.Integer(n)
    P=lambda p:S.Poly(p,x,domain=S.QQ.frac_field(u,v))
    X=P(x);one=P(1)
    U=P(x**4-20*x**3/(s+5)+120*x**2/((s+5)*(s+4))
        -240*x/((s+5)*(s+4)*(s+3))
        +120/((s+5)*(s+4)*(s+3)*(s+2)))
    F=((X-one)*U.diff()+U.mul_ground(s-4)).mul_ground(1/(6*s))
    G=X*X*F
    def J(p):
        if mode=="standard":
            return p.integrate()
        return P(S.integrate(p.as_expr(),(x,0,x)))
    assert J(X*U)==G and U.eval(0)!=0 and U.eval(1)!=0
    assert S.cancel(U.gcd(G).as_expr()-1)==0
    if mode=="standard":
        ginv=G.invert(U)
        pinv=((X-P(u))*(X-P(v))).invert(U)
    else:
        cols=[(G*X**j).rem(U) for j in range(4)]
        mat=S.Matrix(4,4,lambda i,j:cols[j].nth(i))
        inv=mat.inv()*S.Matrix([1,0,0,0])
        ginv=P(sum(inv[i]*x**i for i in range(4)))
        def invlin(t):
            q,r=U.div(X-P(t))
            assert r.degree()==0 and S.cancel(r.nth(0)-U.eval(t))==0
            return q.mul_ground(-1/U.eval(t))
        pinv=(invlin(u)*invlin(v)).rem(U)
    assert (G*ginv).rem(U)==one
    assert ((X-P(u))*(X-P(v))*pinv).rem(U)==one
    hinv=(ginv*(X-P(u))).rem(U)
    assert (G*hinv-(X-P(u))).rem(U).is_zero
    p=[X*(X**(1+j)*F*pinv).rem(U) for j in (0,1)]
    assert all(f.degree()<=4 and f.eval(0)==0 for f in p)
    q=[(J(f)*hinv).rem(U) for f in p]
    det=S.cancel(q[0].nth(2)*q[1].nth(3)-q[1].nth(2)*q[0].nth(3))
    scale=(s-3)*(s-2)*(s-1)
    assert S.cancel(det*scale*U.eval(u)*U.eval(v)-(u-1)**2*(u-v)*(v-1))==0
    print(f"s={n}: exact two-extra determinant denominator scale {scale}")
print("All four finite roles: nonzero under the actual distinctness and hull guards.")
