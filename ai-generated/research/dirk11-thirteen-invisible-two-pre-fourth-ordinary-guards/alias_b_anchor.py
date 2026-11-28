"""Exact driver-free two-ghost fourth numeric alias projection."""
import sympy as S
X,z,a,t,u,v=S.symbols('X z a t u v')
J4=lambda t:42*t**4-84*t**3+56*t*t-14*t+1
J5=lambda t:(2*t-1)*(66*t**4-132*t**3+84*t*t-18*t+1)
Hv,Z0=S.div(J5(z*X)*J4(z)-J4(z*X)*J5(z),X-1,X)
assert Z0==0; hc=S.Poly(Hv,X)
o0=X**3+t*X**2+u*X+v
H1=J4(z)
IR=X**4/5+t*X**3/4+u*X**2/3+v*X/2
JR=X**5/6+t*X**4/5+u*X**3/4+v*X**2/3
R1=(IR-JR).subs(X,1)
tmp=S.Poly(S.rem(IR,o0,X),X)
C=[tmp,S.Poly(S.rem(X*tmp.as_expr(),o0,X),X),S.Poly(S.rem(H1*JR+R1*J4(z*X),o0,X),X)]
A=S.Poly(S.Matrix([[f.nth(i) for f in C] for i in range(3)]).det(method='domain-ge'),t,u,v,domain=S.QQ[z])
print('ordinary alias determinant: terms',len(A.terms()),'total t/u/v',A.total_degree(),flush=True)
Q0,R0=S.div(Hv,X-a,X); Q0=S.Poly(Q0,X)
assert S.expand(R0-Hv.subs(X,a))==0
lead=Q0.LC()
cc=[Q0.nth(i) for i in [2,1,0]]
deg=A.total_degree()
p0=S.Poly(S.expand(sum(coeff*lead**(deg-sum(pw))*S.prod(Q**n for Q,n in zip(cc,pw)) for pw,coeff in A.terms())),a,z,domain=S.QQ)
print('alias anchor bidegree',p0.degree(a),p0.degree(z),flush=True)
F0=S.Poly(Hv.subs(X,a),a,z,domain=S.QQ)
def strip(h):
    fs=h.factor_list()[1]
    print('factors',[(f.degree(a),f.degree(z),i) for f,i in fs],flush=True)
    b=S.Poly(1,a,z,domain=S.QQ)
    for f,e in fs:
        if f.degree(a) or not (f.monic()==S.Poly(z,a,z,domain=S.QQ).monic() or f.monic()==S.Poly(J4(z),a,z,domain=S.QQ).monic()):
            b*=f**e
    return b
P,Q=map(strip,[p0,F0])
print('after strip',[(h.degree(a),h.degree(z)) for h in [P,Q]],flush=True)
rr=S.Poly(S.resultant(P.as_expr(),Q.as_expr(),a),z,domain=S.QQ)
print('resultant',rr.degree(),[(t.degree(),e) for t,e in rr.factor_list()[1]],flush=True)
Jcontact=66*z**4-120*z**3+72*z**2-16*z+1
assert S.expand(J5(z)-J4(z)-2*(z-1)*Jcontact)==0
factors=rr.factor_list()[1]
assert [(p.degree(),e) for p,e in factors]==[(1,52),(4,2),(4,20),(60,1)]
assert [f.monic() for f,e in factors[:3]]==[S.Poly(v,z,domain=S.QQ).monic() for v in [z,Jcontact,J4(z)]]
print('Numeric fourth alias: exact origin-contact- and Jacobi-guarded D60.')
