"""Exact Cauchy specializations at a shared root; these fixtures are not tableaux."""
from flint import nmod_poly
p=1009
X=nmod_poly([0,1],p)
inv=lambda a:pow(int(a),-1,p)
F=X*(132*X**5-330*X**4+300*X**3-120*X**2+20*X-1)
mom=[(inv(j+1)-inv(42))%p for j in range(6)]
L=0*X
for j,v in enumerate([-1,20,-120,300,-330,132],1):
    for i in range(j):L+=v*mom[i]*X**(j-1-i)
g,iL,_=L.xgcd(F); assert g.degree()==0;iL/=g[0]
results=[]
for xi in [0,inv(2)]:
    Q=X-xi
    assert not F(xi) and F.derivative()(xi)
    T=(1+X) if xi==0 else X
    for eps in (0,1):
        base=(-T*Q**(2-eps)*iL)%F
        for c in range(1,p):
            H=base+F*(X**(5-eps)+c)/F.leading_coefficient()
            if H.gcd(H.derivative()).degree()==0 and H(1) and H.derivative()(xi):break
        else:raise AssertionError('no squarefree fixture')
        assert H.degree()==11-eps and not H(xi)
        A,rem=divmod(L*H+T*Q**(2-eps),F)
        assert not rem and A.degree()<=10-eps
        b=A(xi)/H.derivative()(xi); gg=(Q**(1-eps))(xi)/H.derivative()(xi)
        lob=L(xi)/F.derivative()(xi)
        if eps==0:assert not gg and b==lob and b
        else:
            assert gg and b-lob==T(xi)/(F.derivative()(xi)*H.derivative()(xi))
        results.append((xi,eps,int(b),int(gg)))
print('formal fixtures (shared root,active,pool b,pool g)',results)
