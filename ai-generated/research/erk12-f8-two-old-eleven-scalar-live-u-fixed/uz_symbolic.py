import sympy as S
from u_zero import std
p,T=S.symbols("p T")
q=S.Rational;s=q(2,5)
X=S.Poly(T,T)
for u in [q(2,3),q(6,5)]:
    f=std(p,s,u,q)
    assert f['jzero']==0 and any(a!=0 for a in f['E'])
    jq=[S.Poly.from_list(list(reversed(a)),T)for a in f["jq"]]
    r=[S.Poly.from_list(list(reversed(a)),T)for a in f["RS"]]
    E=f["E"]
    c1=jq[0]*(r[1]*E[2]-r[2]*E[1])+jq[1]*(r[2]*E[0]-r[0]*E[2])+jq[2]*(r[0]*E[1]-r[1]*E[0])
    D=X*X*(X-1)*(X-s)*(X-u)
    P,R=divmod(c1,D)
    assert all(S.cancel(c)==0 for c in R.all_coeffs())
    assert P.degree()==2
    for i,c in enumerate(f["d"]):
        assert S.cancel(P.nth(i)-c)==0
    pp=[S.factor(S.cancel(P.nth(i)/P.nth(2)))for i in [0,1]]
    root=-(36*p+19)/(8*p) if u==q(2,3) else (36*p+55)/(40*p)
    assert S.cancel(P.eval(u))==0
    assert S.cancel(P.eval(root))==0
    assert S.cancel((P-P.nth(2)*(X-u)*(X-root)).as_expr())==0
    print('u=',u,'quadratic constant/linear',*pp,flush=True)
    print('actual Jq(u)',*E,flush=True)
