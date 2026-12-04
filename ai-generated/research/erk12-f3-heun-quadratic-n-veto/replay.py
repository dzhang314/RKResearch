
#!/usr/bin/env python3
"""Exact condensation of literal quadratic N/nu tails and the central Jacobi gate."""
import sympy as S
from math import prod
F=S.Rational
t,h=S.symbols("t h")
b=F(1,5);a=F(19,35)
l,u,w,v=map(F,["9/14","5/7","11/14","6/7"])
eta=v/(3*v-2*w)
orders=(F(-1),-a,-2*a*v/3)
nm=eta*(t-v)+h*(t-v)*(t-w)
D3=None;ratio={F(0):F(0)}; residue={}
detn={}; crnum={}
def erow(site,later,with_n,with_d=False):
    A=[];B=[]
    for i in range(3):
        A.append([z**i for z in later]+[-orders[i]])
        B.append(site**(i+1)/(i+1))
    if with_n:
        A.append([ratio[z]for z in later]+[-nm.subs(t,site)])
        B.append(F(0))
    if with_d:
        A.append([z**3 for z in later]+[-D3.subs(t,site)])
        B.append(site**4/4)
    L=S.Matrix(A);R=S.Matrix(B)
    piv=L.T.rref()[1]
    assert len(piv)==L.cols
    P=L[list(piv),:];Q=R[list(piv),:]
    detn[site]=S.factor(P.det())
    P1=P.copy(); P1[:,-1]=Q
    crnum[site]=S.factor(P1.det())
    ans=(P.inv()*Q).applyfunc(S.cancel)
    assert all(S.cancel(v)==0 for v in L*ans-R)
    ratio[site]=S.factor(ans[-1])
    residue[site]=S.factor((sum(z**3*d for z,d in zip(later,ans[:-1]))-site**4/4)/ratio[site])
    print('physical late ratio',site,ratio[site],'guard',detn[site],flush=True)
erow(v,[F(0)],False)
erow(w,[v,F(0)],True)
erow(u,[w,v,F(0)],True)
D3=S.cancel(S.interpolate([(z,residue[z])for z in [u,w,v]],t)).expand()
assert S.degree(D3,t)==2
erow(l,[u,w,v,F(0)],True,True)
assert ratio[v]==F(90,133) and ratio[w]==F(605,912)
assert ratio[u].subs(h,0)==F(37,57) and ratio[l].subs(h,0)==F(3251745,5130304)
J4=66*t**4-132*t**3+84*t**2-18*t+1
J5=(2*t-1)*J4/132
Q=(27720*t**6-83160*t**5+93030*t**4-47460*t**3+10689*t**2-819*t+5)/27720
Hfix=(t-b)*prod(t-F(j,14)for j in range(3,13))
R=S.invert(S.rem(Q*Hfix,J4,t),J4,t)
D=t*S.interpolate([(z,-J5.subs(t,z)/ratio[z])for z in [l,u,w,v]],t)
D=S.factor(D)

half=F(1,2)
m0=S.Poly(S.cancel(D.subs(t,half)).as_numer_denom()[0],h).primitive()[1]
assert m0.degree()==2 and m0.is_irreducible and m0.count_roots(-S.oo,S.oo)==2
print('literal center d(1/2)=0 projection', S.factor(m0.as_expr()),flush=True)
print('real roots',m0.intervals(eps=F(1,10**8)),flush=True)
# A singular later column has no solution if its Cramer numerator does not vanish.
for z in [u,l]:
    aa=S.Poly(detn[z].as_numer_denom()[0],h,domain=S.QQ)
    bb=S.Poly(crnum[z].as_numer_denom()[0],h,domain=S.QQ)
    assert aa.gcd(bb).degree()==0
    assert aa.gcd(m0).degree()==0
    assert bb.gcd(m0).degree()==0
    assert all(S.Poly(S.cancel(g).as_numer_denom()[1],h,domain=S.QQ).gcd(m0).degree()==0 for g in [detn[z],crnum[z],ratio[z]])
assert m0.eval(0)!=0
assert all(S.Poly(S.cancel(g).as_numer_denom()[0],h,domain=S.QQ).gcd(m0).degree()==0 for g in [S.Poly(D,t).LC(),S.Poly(D3,t).LC()])
sg=[]
for ff,mm in S.factor_list(m0.as_expr(),h)[1]:
    f=S.Poly(ff,h,domain=S.QQ).monic()
    af=S.QQ.algebraic_field((f,h))
    one,zero=af.one,af.zero
    theta=af.unit
    def valh(z):
        num,den=S.cancel(z).as_numer_denom()
        def ev(q):
            o=zero
            for a in S.Poly(q,h).all_coeffs():o=o*theta+af.convert(a)
            return o
        return ev(num)/ev(den)
    def Pt(z):return S.Poly.from_dict({I:valh(v)for I,v in S.Poly(z,t).terms()},t,domain=af)
    T=Pt(t); H0=Pt(t-half);Dk=Pt(D);Jq=Pt(J4)
    dk=Dk.exquo(T*H0)
    assert dk.degree()==2 and dk.gcd(dk.diff()).degree()==0
    assert Dk.gcd(T).degree()==1 and Dk.gcd(T*T).degree()==1
    assert Dk.gcd(H0*H0).degree()==1
    assert Dk.gcd(T-1).degree()==0 and Dk.gcd(Jq).degree()==0
    R0=(Pt(R)*Dk).rem(Jq)
    fcs=[(T-1)*H0,dk,dk*(T-1),dk*H0]
    for j,q in enumerate(fcs):
        d3=(R0*q).rem(Jq).rep.nth(3)
        print('fixed factor type',j,'nonzero cubic coefficient',d3!=zero,flush=True)
        if d3==zero:sg.append((f,j))
    for j,q in enumerate([T-1,H0,(T-1)*H0]):
        a0=(R0*q*T).rem(Jq).rep.nth(3)
        a1=(R0*q).rem(Jq).rep.nth(3)
        r=S.Poly.from_dict({(1,):-a1,(0,):a0},t,domain=af)
        dv=r.gcd(dk)
        print('moving factor type',j,'coprime',dv.degree()==0,flush=True)
        if dv.degree()!=0:sg.append((f,j+4))
assert not sg,sg
print('All quadratic N/nu branches with the independent isotropic rank close at the literal center and polynomial cofactor.',flush=True)
