#!/usr/bin/env python3
"""True nonmonomial six-row inlet with both original quadratic truncations."""
from pathlib import Path
from hashlib import sha256
from types import SimpleNamespace
import sys
R=Path(__file__).resolve().parents[1]
F=R/"dirk14-wide-w9-six-and-gates"
P=F/"SHA256SUMS"
assert sha256(P.read_bytes()).hexdigest()=="9eb585d930541619eeb6d9a2bcc27d14ffc544a02be6d5eedcf83823c7358437"
for ln in P.read_text().splitlines():
    h,f=ln.split(maxsplit=1)
    assert sha256((F/f).read_bytes()).hexdigest()==h
sys.path.insert(0,str(F))
from frame import B,D,Z,I,X,fit,hull,ctx,c,J,guard,lins,powv,dp,rat,Mx
ctx.dps=230
centres=(
"-0.72962479715174933916207172887957577526127087420908351735666036549563663794368808011007144284817126566874162009270081389784761176738875915105",
"-1.7309978294851078696895888743527069891079119660774070045769561885185832690145988555730340972280358459796532458063442510438983135580044858842",
"-0.21391591351368470713653395792061242128478662628292737698889992145692513582754033073006353924111034811166175734005906925206816526085209212768",
)
def block(q,p4=rat(6,5)):
    k,v,b=q
    hu=k**3*(2-k)/(2*k-1)
    p2=(hu/k-I-b*(k*k-I)-p4*(k**3-I))/(k-I)
    p=X*(p4*X**3+b*X**2+p2*X+(I-b-p4-p2))
    labels=[I,k,2*I,v]
    M=hull([Z,*labels])
    hs=[p(a)for a in labels]
    for i,a in enumerate(labels):
        guard(a);guard(hs[i])
        for w in labels[:i]:guard(a-w)
    V,W,minusK=[fit(labels,[J(g)(a)/h for a,h in zip(labels,hs)])for g in (p,X*p,M)]
    f=[V[3],W[3],minusK[3]]
    return SimpleNamespace(k=k,v=v,b=b,p=p,M=M,V=V,W=W,K=-minusK,
                           f=f,labels=labels,hs=hs)

def symbolic_base_derivative():
    from sympy import Matrix,Poly,Rational as Q,prod,cancel,diff,symbols
    Y,k,v,b=symbols("Y k v b")
    h=k**3*(2-k)/(2*k-1)
    p2=(h/k-1-b*(k*k-1)-(k**3-1))/(k-1)
    p=Y*(Y**3+b*Y**2+p2*Y-b-p2)
    xx=[1,k,2,v]
    M=Y*prod(Y-x for x in xx)
    jj=lambda f:Poly(f,Y).integrate().as_expr()
    f=[]
    for g in (p,Y*p,M):
        u=jj(g)
        f.append(sum(u.subs(Y,x)/(p.subs(Y,x)*prod(x-t for t in xx if t!=x))for x in xx))
    base={k:-1,v:-2,b:0}
    assert all(cancel(e.subs(base))==0 for e in f)
    A=Matrix([[cancel(diff(e,x).subs(base))for x in (k,v,b)]for e in f])
    assert A==Matrix([[Q(-1,45),0,0],[Q(1,36),0,Q(1,24)],[Q(-11,288),Q(1,24),Q(1,192)]])
    assert A.det()==Q(1,25920)

def isolate():
    def ev(x,p4=rat(6,5)):
        H=block([c.var(t,j)for j,t in enumerate(x)],p4)
        return H,Mx([[t.v]for t in H.f]),Mx([t.ds[:3]for t in H.f])
    H,F,D=ev([B(-1),B(-2),B(0)],I)
    assert all(0 in z for z in F)
    assert 0 in D.det()-B(1)/25920
    m=[B(x).mid()for x in centres]
    radius=B("1e-105").upper()
    _,F,D=ev(m)
    inv=Mx([[t.mid()for t in line]for line in D.inv().tolist()])
    assert 0 not in inv.det()
    H,Fbox,D0=ev([t+B(0,radius)for t in m])
    E=Mx([[1,0,0],[0,1,0],[0,0,1]])-inv*D0
    assert all(sum((abs(t).upper()for t in row),B(0))<B("1e-4")for row in E.tolist())
    assert all(abs(t)<radius/3 for t in inv*F)
    assert all(0 in t for t in Fbox)
    assert B("3.89e-5")<D0.det()<B("3.90e-5")
    assert B("-.214")<H.b.v<B("-.213")
    assert all(abs(h.v)>B(".4")for h in H.hs)
    print("Nonmonomial p4=6/5 has an outward common zero of the three true degree-three cardinal coefficients, with live derivative rank.")
    return H

def physical(H):
    Y=[Z,I,*[a/4 for a in H.labels]]
    r,u,z,v=Y[2:]
    g=[Z,rat(1,6),Z,Z,Z,Z]
    gamma=r**3/(36*(r-I))/H.hs[0]
    h=[Z,Z,*[gamma*s for s in H.hs]]
    hr,hu,hz,hv=h[2:]
    ell=3*(r-I)*(r-2)
    assert 0 in (hu+u**3*(2*r-u)/(36*(r-I)*(r-2*u))).v
    def solve(x,n,more):
        return lins([powv(Y[:x],j)for j in range(n)]+([g[:x]]if len(more)>n else []),more)
    A=[[Z],[rat(1,2),rat(1,2)],
       solve(3,3,[r,r*r/2,r**3/3]),solve(4,4,[u,u*u/2,u**3/3,u**4/4+ell*hu]),
       solve(5,4,[z,z*z/2,z**3/3,z**4/4+ell*hz,hz])]
    P4=fit(Y[2:5],[(dp(A[j],powv(Y,4))-Y[j]**5/5)/h[j]for j in range(2,5)])
    Q0=fit(Y[2:5],[dp(A[j],h)/h[j]for j in range(2,5)])
    A.append(solve(6,5,[v,v*v/2,v**3/3,v**4/4+ell*hv,v**5/5+hv*P4(v),hv]))
    C=fit(Y[2:6],[(dp(A[j],powv(Y,5))-Y[j]**6/6)/h[j]for j in range(2,6)])
    R,S=[fit(Y[2:6],[dp(A[j],[x**k*t for x,t in zip(Y,h)])/h[j]for j in range(2,6)])for k in (1,2)]
    guard(P4[2]);guard(Q0[2])
    assert 0 in C[3].v and abs(C[3].v)<B("1e-80")
    assert 0 in R[3].v and abs(R[3].v)<B("1e-80")
    assert all(abs((a-b).v)>B(".18")for i,a in enumerate(Y)for b in Y[:i])
    assert all(abs(a.v)>B("2e-4")for a in h[2:])
    T=lambda f:ell*f[3]+P4*f[4]+C*f[5]
    E=lambda f:6*((f(Z)+f(I))/2-J(f)(I))
    features=[powv(Y,j)for j in range(6)]+[g]+[[a**k*t for a,t in zip(Y,h)]for k in range(3)]
    for A0,y,g0,h0 in zip(A,Y,g,h):
        target=[y**(k+1)/(k+1)+g0*E(X**k)+h0*T(X**k)(y)for k in range(6)]+[
                g0/2+h0,h0*Q0(y),h0*R(y),h0*S(y)]
        err=[dp(A0,f)-t for f,t in zip(features,target)]
        assert len(err)==10 and all(0 in t.v and abs(t.v)<B("1e-80")for t in err)
    assert [len(row)for row in A]==list(range(1,7))
    print("All 60 true original checks on six causal rows, both original C3=R3=0 and live physical Q2. No repeated successor or weight attachment.")

if __name__=="__main__":
    symbolic_base_derivative()
    physical(isolate())
