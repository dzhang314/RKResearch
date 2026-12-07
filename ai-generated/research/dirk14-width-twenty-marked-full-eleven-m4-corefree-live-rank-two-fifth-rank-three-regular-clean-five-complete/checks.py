#!/usr/bin/env python3
import sys
import sympy as S
from flint import nmod_poly,fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx

direct=len(sys.argv)>1 and sys.argv[1]=="direct"
x,r,t=S.symbols("x r t")
D=429*x**6-1287*x**5+1485*x**4-825*x**3+225*x**2-27*x+1
Dr=D.subs(x,r)
P,tail=S.div(D,x-r,x)
assert S.expand(tail-Dr)==0

def J(f):
    if direct:
        return S.expand(S.integrate(f.subs(x,t),(t,0,x)))
    return S.expand(sum(c*x**(k[0]+1)/(k[0]+1) for k,c in S.Poly(f,x).terms()))
def red(f):
    return S.rem(S.expand(f),Dr,r)
def inv(f):
    g=red(f)
    assert S.gcd(Dr,g)==1
    return S.invert(g,Dr,r)
def remP(f):
    p=S.Poly(S.rem(f,P,x),x)
    return S.expand(sum(red(p.nth(k))*x**k for k in range(5)))
def redcoeff(f):
    p=S.Poly(f,x)
    return S.expand(sum(red(p.nth(k))*x**k for k in range(p.degree()+1)))

K=J(x*P)
delta=red(K.subs(x,r)*inv(r*P.subs(x,r)))
a0=red((J(P).subs(x,r)-delta*P.subs(x,r))*inv(P.subs(x,0)))
quot,tail=S.div(P.subs(x,t)-P,t-x,t)
assert tail==0
if direct:
    integral=S.integrate(quot,(t,0,r))
else:
    integral=sum(c*r**(k[0]+1)/(k[0]+1) for k,c in S.Poly(quot,t).terms())
W=red(integral-a0*quot.subs(t,0)-delta*quot.subs(t,r))
G=x*(x-r)
H=[S.expand(G**3*x**j) for j in range(2)]
Hp=[S.diff(h,x) for h in H]
A=[remP(-W*h) for h in Hp]
B=[remP(-W*h) for h in H]
assert all(S.degree(a,x)<=3 for a in A)
assert all(S.degree(b,x)<=4 for b in B)
Delta=redcoeff(A[0]*B[1]-A[1]*B[0])
assert S.degree(Delta,x)==7

def guard_den(pr):
    for f in [P,W,delta,a0,Delta]+A+B+Hp:
        for c in S.Poly(f,x,r,domain=S.QQ).coeffs():
            assert int(S.denom(c))%pr!=0

def coeffs_mod(poly,rr,pr):
    out=[]
    pp=S.Poly(poly,x)
    for j in range(pp.degree()+1):
        c=pp.nth(j).subs(r,rr)
        n,de=S.fraction(c)
        assert int(de)%pr!=0
        out.append(int(n)*pow(int(de),-1,pr)%pr)
    return out

def elimination(mat,want_det=False):
    M=[row[:] for row in mat]
    nrow,ncol=len(M),len(M[0])
    rk=0
    det=M[0][0]*0+1
    for j in range(ncol):
        piv=next((i for i in range(rk,nrow) if M[i][j]!=0),None)
        if piv is None:
            if want_det: return M[0][0]*0
            continue
        if piv!=rk:
            M[rk],M[piv]=M[piv],M[rk]
            det=-det
        v=M[rk][j];det*=v
        M[rk]=[a/v for a in M[rk]]
        for i in range(rk+1,nrow):
            a=M[i][j]
            if a!=0:
                M[i]=[u-a*b for u,b in zip(M[i],M[rk])]
        rk+=1
        if rk==nrow: break
    return det if want_det else rk

def padded_resultant(f,g,F):
    # Both formal degrees are five; f has actual degree five.
    M=[]
    for pol in [f,g]:
        c=[pol[k] for k in range(5,-1,-1)]
        for i in range(5):
            M.append([F(0)]*i+c+[F(0)]*(4-i))
    return elimination(M,want_det=True)

for pr in (1237,1361):
    guard_den(pr)
    assert 429%pr!=0
    roots=[rr for rr in range(pr) if (429*rr**6-1287*rr**5+1485*rr**4-825*rr**3+225*rr**2-27*rr+1)%pr==0]
    assert len(roots)==6
    factors_by_role=[]
    extension_count=0
    resonance_count=0
    delta_degree=0
    for rr in roots:
        dp=nmod_poly(coeffs_mod(Delta,rr,pr),pr)
        assert dp.degree()==7
        factors=dp.factor()[1]
        assert all(exp==1 for _,exp in factors)
        assert sum(fac.degree() for fac,exp in factors)==7
        factors_by_role.append((rr,[fac.degree() for fac,exp in factors]))
        delta_degree+=7
        for fac,exp in factors:
            F=fq_default_ctx(modulus=fmpz_mod_poly_ctx(pr)([int(c) for c in fac.coeffs()]))
            FP=fq_default_poly_ctx(F)
            d=F.gen();rrF=F(rr);theta=FP([0,1])
            assert FP([F(c) for c in coeffs_mod(Delta,rr,pr)]).evaluate(d)==0
            def pol(f):
                return FP([F(c) for c in coeffs_mod(f,rr,pr)])
            a,b=pol(A[0]).evaluate(d),pol(A[1]).evaluate(d)
            assert a!=0 or b!=0
            p=pol(P)
            assert p.evaluate(d)!=0
            jp=b*pol(Hp[0])-a*pol(Hp[1])
            assert not jp.is_zero()
            tests=[p,p*theta,jp]
            # n_k numerator n0*A_k+mu*B_k over D_1...D_k.
            Dks=[1-(k+1)*theta for k in range(1,7)]
            Ds=[FP(1)]
            for dk in Dks: Ds.append(Ds[-1]*dk)
            Ak=[FP(1)];Bk=[FP(0)]
            for k in range(1,7):
                Ak.append(-(k+1)*theta*d*Ak[-1])
                Bk.append(-(k+1)*theta*d*Bk[-1]+(k+1)*rrF**k*Ds[k-1])
            PK=[];QK=[]
            for k in range(7):
                tail=FP(1)
                for dk in Dks[k:]: tail*=dk
                PK.append(Ak[k]*tail);QK.append(Bk[k]*tail)
            U=[sum((f[k]*PK[k] for k in range(7)),FP(0)) for f in tests]
            V=[sum((f[k]*QK[k] for k in range(7)),FP(0)) for f in tests]
            M=[]
            for i,j in [(0,1),(0,2)]:
                q,rem=divmod(U[i]*V[j]-U[j]*V[i],Ds[-1])
                assert rem.is_zero()
                assert q.degree()<=5
                M.append(q)
            assert M[0].degree()==5
            if direct:
                assert padded_resultant(M[0],M[1],F)!=0
            else:
                assert M[0].gcd(M[1]).degree()==0
            extension_count+=1
            # All reciprocal resonances are checked without denominator division.
            for j in range(1,7):
                th0=F(j+1)**-1
                mat=[]
                for k in range(1,7):
                    row=[F(0) for l in range(8)]
                    row[k]=1-(k+1)*th0
                    row[k-1]=(k+1)*th0*d
                    row[-1]=-(k+1)*rrF**k
                    mat.append(row)
                for f in tests:
                    mat.append([f[k] for k in range(7)]+[F(0)])
                if direct:
                    assert any(elimination(mat[:i]+mat[i+1:],want_det=True)!=0 for i in range(9))
                else:
                    assert elimination(mat)==8
                resonance_count+=1
    print("Prime",pr,"roles",factors_by_role)
    print("D/Delta total degree",delta_degree,"extension factors",extension_count,
          "nonresonant resultants passed",extension_count,"resonance ranks passed",resonance_count)
print("PASS: genuine five-predecessor regular first-nonzero normal dirty pivot is impossible.")
