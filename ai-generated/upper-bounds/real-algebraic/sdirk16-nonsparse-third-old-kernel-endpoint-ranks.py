#!/usr/bin/env python3
"""Exact paired hull ranks for paid short mean kernels in the fixed-head chart."""
assert __debug__
from pathlib import Path
from runpy import run_path
from math import comb, prod
from sys import argv
from itertools import permutations
from sympy import Poly, symbols
from sympy.polys.agca.extensions import MonogenicFiniteExtension as Ext
from sympy.polys.domains import GF
from sympy.polys.rings import ring
base=Path(__file__).resolve().parent
head=run_path(str(base/"sdirk16-sealed-head-field-check.py"))
p,roots=head["SCALAR_PLACE"]
assert p==1019
for F0,root in zip(head["data"](p,*roots[:3]),roots):
    head["simple"](F0,root)
inv0=lambda z:pow(z%p,-1,p)
mom,RB,den=head["scalar_moment_model"](*roots,p)
_,Mbank=head["_scalar_moment_rows"](*roots,p)
assert den==274
def csolve(V):
    return [head["_det5"]([[V[i]if k==j else Mbank[i][k]for k in range(5)]
                          for i in range(5)],p)*inv0(den)%p for j in range(5)]
VB=[csolve((0,0,0,1,0)),csolve((0,0,0,0,1))]
a=symbols("a")
rpoly=lambda J:Poly.from_list(list(J)[::-1],a,modulus=p)
oa_poly=(rpoly(sum(X[j]for X in RB)%p for j in range(5)),rpoly(sum(U)%p for U in RB))

def exponents(d):
    assert d>=0
    return [(i,j,d-i-j)for i in range(d+1)for j in range(d-i+1)]

def mixed_matrix(forms,d,R):
    rows=[]
    cols=exponents(d)
    for F,h in forms:
        for v in exponents(d-h):
            w=F.mul_monom(v)
            rows.append([w.get(t,R.domain.zero)for t in cols])
    return rows

def rank(K,m):
    S=[r[:]for r in m];n=len(S[0]);u=0
    for j in range(n):
        k=next((k for k in range(u,len(S))if S[k][j]),None)
        if k is None:continue
        S[u],S[k]=S[k],S[u]
        q=S[u][j].inverse()
        for k in range(u+1,len(S)):
            w=S[k][j]*q
            if w:
                S[k][j]=K.zero
                for h in range(j+1,n):S[k][h]=S[k][h]-w*S[u][h]
        u+=1
        if u==len(S):break
    return u

def forms(K,ares,role,e=None,outside_terminal=False,*,ratio_free=False,ratio_free_fourth=False,nodes=None):
    assert not ratio_free or (e is None and not outside_terminal)
    assert not ratio_free_fourth or (e is not None and not ratio_free)
    R,w0,w1,w2=ring("w0,w1,w2",K)
    one=K.one
    r,s=((ares,one)if role else (one,ares)) if nodes is None else nodes
    def ev(P,r):
        z=K.zero
        for u in P[::-1]:z=z*r+u
        return z
    def rt(T):
        return [(K.convert(q)+T*K.convert(r)+T*T*K.convert(s))for q,r,s in zip(*RB)]
    def vt(T):
        return [(K.convert(q)+T*K.convert(r))for q,r in zip(*VB)]
    Pr=rt(r)
    if e is None:
        Vr=vt(r);Rs=rt(s)
        assert not ev(Pr,s) and ev(Vr,r)
        tap=-ev(Rs,r)/ev(Vr,r)
        Ps=[a+tap*b for a,b in zip(Rs,Vr)]
        ds=ev(Ps,s)
    elif outside_terminal:
        Re=rt(e);Ve=vt(e)
        assert not ev(Re,r) and not ev(Re,s) and ev(Ve,s)
        tap=-ev(Pr,s)/ev(Ve,s)
        Pr=[a+tap*b for a,b in zip(Pr,Ve)]
        ds=K.one
    else:
        assert not ev(Pr,s)
        ds=K.one
    dr=ev(Pr,r)
    assert r-s
    assert dr and ds
    # In the one-outside frame w2 is the free distinguished-s read,
    # and the middle hull is (X-e)(w0+w1 X).
    W=[w0,w1,w2] if e is None else [-w0*e,w0-w1*e,w1]
    Q=[R.one*(r*s),R.one*(-r-s),R.one]
    def pmul(A,B):
        V=[R.zero]*(len(A)+len(B)-1)
        for j,a in enumerate(A):
            for k,b in enumerate(B):V[j+k]=V[j+k]+a*b
        return V
    def M(A):
        return sum((U*m for U,m in zip(A,mom)),R.zero)
    def ve(A,x):
        Y=R.zero
        for v in A[::-1]:Y=Y*x+v
        return Y
    A=[M([R.zero]*j+pmul(Q,W))for j in range(3)]
    A0,A1,A2=A
    ir=(r-s).inverse()
    idr=dr.inverse()
    ids=ds.inverse()
    def mu(H):
        return [(H[j-1]*inv0(j)if j else R.zero)-(H[j]if j<len(H)else R.zero)
                for j in range(len(H)+1)]
    def Xi(H,WW=W,read_s=w2):
        # Signed complementary moment. For a middle s, its free read is
        # (D_s-delta_s)/((s-y)(s-z)) in the unscaled complementary hull.
        sr=ve(WW,s)*ids if e is None else -read_s*ir
        return M(pmul(WW,H))-ve(H,r)*ve(WW,r)*idr-ve(H,s)*sr
    v1,u1,ux=[Xi([R.zero]*j+[R.one])for j in range(3)]
    vx=u1
    f,g,c,C0=[Xi(mu(V))for V in ([R.one],[R.zero,R.one],Q,[R.zero]+Q)]
    D=A1*A1-A0*A2
    V=c*A1-C0*A0
    Z=c*A2-C0*A1
    F=f*D-u1*V+v1*Z
    G=g*D-ux*V+vx*Z
    assert A0*Z-A1*V+c*D==R.zero
    assert A1*Z-A2*V+C0*D==R.zero
    if ratio_free:
        # Third-live comparison, with fourth clock v latent:
        # complement of the (y,third) pair is (V X-Z)(X-v).
        def third(WW):
            fw,gw,cw,Cw=[Xi(mu(B),WW)for B in
                          ([R.one],[R.zero,R.one],Q,[R.zero]+Q)]
            return [((c*Z-C0*V)*D*fw0
                     -(Z*cw-V*Cw)*(u*V-v0*Z)
                     -D*(c*Cw-C0*cw)*(u*c-v0*C0))
                    for fw0,u,v0 in ((fw,u1,v1),(gw,ux,vx))]
        h0,h1=third([R.zero,-Z,V]),third([Z,-V,R.zero])
        norms=[w2*m*m-w1*m*n+w0*n*n for m,n in zip(h0,h1)]
        return R,((F,3),(G,3),*((N,15)for N in norms)),(D,V,Z),(C0,f,g)
    if ratio_free_fourth:
        # The first two scaled reads span the rows U,W below. In the
        # (y,third) observer the fourth is the distinguished s, and the
        # other outside clock e is the outside endpoint, not a free root.
        WW=pmul([R.one*(-e),R.one],[-Z,V])
        WW=[a*(w1*s+w0)for a in WW]
        t=(V*s-Z)*w2
        B=([R.one],[R.zero,R.one],Q,[R.zero]+Q)
        fw,gw,cw,Cw=[Xi(mu(H),WW,t)for H in B]
        Vw,Zw=cw*A1-Cw*A0,cw*A2-Cw*A1
        U,Wrow=[u1,ux,A1,A2],[v1,vx,A0,A1]
        raw=[Xi(H,WW,t)for H in B]
        read_s=[ve(mu(H),s)for H in B]
        mat=[U,Wrow,raw,read_s]
        G4=sum(((-1)**sum(j[i]>j[k]for i in range(4)for k in range(i+1,4))
                *prod(mat[i][j[i]]for i in range(4))for j in permutations(range(4))),R.zero)
        rows=((F,3),(G,3),(fw*D-u1*Vw+v1*Zw,5),(gw*D-ux*Vw+vx*Zw,5),(G4,5))
        return R,rows,(D,V,Z),(c,C0,f,g)

    def gp(x):
        return 2*x-one-x*x*K.convert(inv0(2))
    gr,gs=gp(r),gp(s)
    assert gr and gs
    def N(j,x,b,h):
        return M([R.zero]*j+pmul([R.one*(-b),R.one],W))-h*x**j
    read_r=ve(W,r)*(r-s)*idr
    read_s=ve(W,s)*(s-r)*ids if e is None else w2
    R0,R1,R2=(N(j,r,s,read_r)*gr-N(j,s,r,read_s)*gs for j in range(3))
    RR=(c*R2-C0*R1)*V+(C0*R0-c*R1)*Z
    return R,((F,3),(G,3),(RR,4)),(D,V,Z)

def both_distinguished_fibres(role,A):
    expected=((4,),(1,1))[role]
    assert A.degree()==(4,2)[role] and A.gcd(A.diff()).degree()==0
    factors=A.factor_list()[1]
    assert tuple(B.degree()for B,k in factors)==expected
    assert all(k==1 and B.is_irreducible for B,k in factors)
    assert A.monic()==prodpoly([B.monic()for B,k in factors])
    return [Ext(B.monic())for B,_ in factors],expected

def both_distinguished():
    d=6
    target=3*comb(d,2)-2*comb(d-1,2)
    assert target==25
    for role,A in enumerate(oa_poly):
        fields,expected=both_distinguished_fibres(role,A)
        for K in fields:
            R,F,(Delta,_,_)=forms(K,K.generator,role)
            assert Delta and all(w and {sum(t)for t in w.monoms()}=={h} for w,h in F)
            mat=mixed_matrix(F,d,R)
            assert (len(mat),len(mat[0]))==(26,28)
            assert rank(K,mat)==target
        print("Paid third-old kernel, distinguished (T,tau)",(("1","a"),("a","1"))[role],
              "endpoint factors",expected,"all true denominator guards; degree-six rank",target,flush=True)

def both_distinguished_ratio_free():
    d=16
    target=3*comb(d,2)-2*comb(d-1,2)
    assert target==150
    for role,A in enumerate(oa_poly):
        fields,expected=both_distinguished_fibres(role,A)
        for K in fields:
            R,rows,(Delta,_,_),guards=forms(K,K.generator,role,ratio_free=True)
            assert Delta and all(F and {sum(t)for t in F.monoms()}=={h} for F,h in rows)
            assert rank(K,mixed_matrix([(F,1)for F in guards],1,R))==3
            mat=mixed_matrix(rows,d,R)
            assert (len(mat),len(mat[0]))==(216,153)
            assert rank(K,mat)==target
        print("Paid second-old kernel, distinguished (T,tau)",(("1","b"),("b","1"))[role],
              "endpoint factors",expected,"ratio-free ranks 3 and 150.",flush=True)

def prodpoly(factors):
    out=factors[0]
    for F in factors[1:]:out=out*F
    return out


AEL,Aa,Ee=ring("a,e",GF(p))
XiNode=symbols("xi")

def penultimate(role):
    # M((X-e)Q*, X(X-e)Q*) and the paid D_T row on P_2.
    Q=[Aa,-(Aa+1),AEL.one]
    W=[-Ee*Q[0],Q[0]-Ee*Q[1],Q[1]-Ee,Q[2]]
    T=Aa if role else AEL.one
    def moment(A,j):
        return sum((x*m for x,m in zip(A,mom[j:])),AEL.zero)
    def mu(A):
        return [(A[j-1]*inv0(j)if j else AEL.zero)
                -(A[j]if j<len(A)else AEL.zero)for j in range(len(A)+1)]
    rows=[[moment(W,i+j)for j in range(3)]for i in range(2)]
    rows.append([moment(mu([AEL.zero]*j+Q),1)-T*moment(mu([AEL.zero]*j+Q),0)
                 for j in range(3)])
    return sum(((-1)**sum(q[i]>q[j]for i in range(3)for j in range(i+1,3))
                *prod(rows[i][q[i]]for i in range(3))for q in permutations(range(3))),AEL.zero)

def trim(A):
    while A and not A[-1]:
        A.pop()
    return A

def univ_gcd(A,B):
    A=trim(A[:]);B=trim(B[:])
    while B:
        d=len(B)-1;z=B[-1].inverse()
        while len(A)>=len(B):
            c=A.pop()*z;offset=len(A)-d
            for j,v in enumerate(B[:-1]):
                A[j+offset]-=c*v
            trim(A)
        A,B=B,A
    v=A[-1].inverse()
    return [v*t for t in A]

def one_outside_with_distinguished_terminal():
    for role,P0 in enumerate(oa_poly):
        G=penultimate(role)
        assert G.degree(Ee)==2
        P=AEL.from_dict({(k[0],0):c for k,c in P0.terms()})
        lead=Poly.from_dict({(i,):int(c) for (i,j),c in G.items()if j==2},a,modulus=p)
        assert P0.gcd(lead).degree()==0
        Gp=sum((Aa**i*(Ee-Aa)**j*c for (i,j),c in G.items()),AEL.zero)
        R=P.resultant(Gp)
        Y=Poly.from_dict({k:int(c)%p for k,c in R.items()},XiNode,modulus=p)
        assert Y.degree()==2*P0.degree() and Y.gcd(Y.diff()).degree()==0
        factors=Y.factor_list()[1]
        assert tuple(F.degree()for F,k in factors)==((8,),(2,2))[role]
        assert all(k==1 and F.is_irreducible for F,k in factors)
        assert prodpoly([F.monic()for F,k in factors])==Y.monic()
        for F,_ in factors:
            K=Ext(F.monic());xi=K.generator
            A=[K.convert(int(c))for c in reversed(P0.all_coeffs())]
            B=[sum((K.convert(int(c))*xi**j for (i,j),c in Gp.items()if i==n),K.zero)
               for n in range(Gp.degree(Aa)+1)]
            C=univ_gcd(A,B)
            assert len(C)==2 and C[1]==K.one
            aa=-C[0];ee=xi-aa
            assert not sum((v*aa**j for j,v in enumerate(A)),K.zero)
            assert not sum((K.convert(int(v))*aa**i*ee**j for (i,j),v in G.items()),K.zero)
            yield K,aa,ee,role,False,F.degree()

def one_outside_with_distinguished_penultimate():
    E=oa_poly[1]
    factors=E.factor_list()[1]
    assert E.degree()==2 and all(F.degree()==k==1 for F,k in factors)
    for F,k in factors:
        ee=int(-F.monic().nth(0))%p
        R=rpoly((r0+ee*r1+ee**2*r2)%p for r0,r1,r2 in zip(*RB))
        A=R.exquo(rpoly([-1,1]))
        assert A.degree()==3 and A.gcd(A.diff()).degree()==0
        factorsA=A.factor_list()[1]
        assert tuple(B.degree()for B,k in factorsA)==(1,2)
        assert all(k==1 and B.is_irreducible for B,k in factorsA)
        assert prodpoly([B.monic()for B,k in factorsA])==A.monic()
        for B,k in factorsA:
            K=Ext(B.monic());aa=K.generator
            for role in (0,1):
                yield K,aa,K.convert(ee),role,True,B.degree()

def first_jet_check(K,F,D,V,Z,s):
    # At [0:0:1] after dehomogenizing the free distinguished read to 1.
    a,b=(V.get((1,0,1),K.zero),V.get((0,1,1),K.zero))
    c,d=(Z.get((1,0,1),K.zero),Z.get((0,1,1),K.zero))
    assert not V.get((0,0,2),K.zero) and not Z.get((0,0,2),K.zero)
    assert a*d-b*c
    j0,j1=c-s*a,d-s*b
    assert not any(D.get(idx,K.zero)for idx in ((0,0,2),(1,0,1),(0,1,1)))
    for P,h in F:
        assert P and {sum(t)for t in P.monoms()}=={h} and not P.get((0,0,h),K.zero)
        u,v=P.get((1,0,h-1),K.zero),P.get((0,1,h-1),K.zero)
        assert u*j1==v*j0
        if h==5:
            assert not u and not v

def one_outside_rank(K,data,s,ratio_free_fourth):
    R,F,(D,V,Z)=data[:3]
    first_jet_check(K,F,D,V,Z,s)
    if ratio_free_fourth:
        assert rank(K,mixed_matrix([(H,1)for H in data[3]],1,R))==3
    mat=mixed_matrix(F,6,R)
    assert (len(mat),len(mat[0]))==((29,28)if ratio_free_fourth else (26,28))
    assert rank(K,mat)==24

def one_outside(*,ratio_free_fourth=False):
    counts={}
    old_fibres=(*one_outside_with_distinguished_terminal(),*one_outside_with_distinguished_penultimate())
    for K,aa,ee,role,out,n in old_fibres:
        data=forms(K,aa,role,ee,out,ratio_free_fourth=ratio_free_fourth)
        s=K.one if role else aa
        one_outside_rank(K,data,s,ratio_free_fourth)
        counts.setdefault((out,role),[]).append(n)
    assert counts=={(False,0):[8],(False,1):[2,2],(True,0):[1,2,1,2],(True,1):[1,2,1,2]}
    if ratio_free_fourth:
        print("Paid second-old kernel, one distinguished endpoint, labelled fourth: factor degrees",
              counts,"c-guard rank3, independent first jets and degree-six rank24 on all 11 fibres.",flush=True)
    else:
        print("Paid third-old kernel, one distinguished endpoint: factor degrees",
              counts,"first jets independent, degree-six rank24 on all 11 fibres.",flush=True)


def support_one_terminal_one():
    # Actual R_1(r)=R_1(s)=0. Its reduction is irreducible quartic;
    # once r is named, the three other roots are its Frobenius mates.
    F=oa_poly[0]
    fields,shape=both_distinguished_fibres(0,F)
    assert shape==(4,) and len(fields)==1
    K=fields[0]
    r=K.generator
    roots=[r**(p**j)for j in range(4)]
    A=[K.convert(int(v))for v in reversed(F.all_coeffs())]
    assert all(not sum((v*x**j for j,v in enumerate(A)),K.zero)for x in roots)
    assert all(x!=u for i,x in enumerate(roots)for u in roots[:i])
    for s in roots[1:]:
        data=forms(K,r,0,K.one,True,nodes=(r,s),ratio_free_fourth=True)
        one_outside_rank(K,data,s,True)
    print("Paid first-old kernel, terminal 1, one distinguished penultimate, labelled fourth:",
          "quartic Frobenius offsets 1,2,3; c rank3, first jet rank2, degree-six rank24.",flush=True)



class ResidueRows:
    """Literal polynomial rows, with ascending clock coefficients."""
    def __init__(self,R):
        self.R=R
        self.z,self.o=R.zero,R.one
        self.m=[R.domain.convert(c)for c in mom]

    def mul(self,A,B):
        C=[self.z]*(len(A)+len(B)-1)
        for i,x in enumerate(A):
            for j,y in enumerate(B):
                C[i+j]+=x*y
        return C

    def hull(self,*xs):
        H=[self.o]
        for x in xs:
            H=self.mul(H,[-x,self.o])
        return H

    def M(self,A,i=0):
        assert i+len(A)<=len(self.m)
        return sum((x*c for x,c in zip(A,self.m[i:])),self.z)

    def mu(self,A):
        z=self.z
        return [(A[j-1]*inv0(j)if j else z)-(A[j]if j<len(A)else z)
                for j in range(len(A)+1)]

    def ev(self,A,x):
        return sum((x**j*a for j,a in enumerate(A)),self.z)

    def evh(self,A,x,y,d):
        assert len(A)<=d+1
        return sum((x**j*y**(d-j)*a for j,a in enumerate(A)),self.z)

    def rt(self,T):
        return [self.o*a+T*b+T*T*c for a,b,c in zip(*RB)]

    def delta(self,Q,T):
        return [self.M(H,1)-T*self.M(H)
                for H in (self.mu([self.z]*i+Q)for i in range(3))]

    def endpoint_minors(self,Q,T,e):
        W=self.mul(Q,self.hull(T,e))
        N=[self.M(W,i)for i in range(3)]
        D=self.delta(Q,T)
        return [N[i]*D[j]-N[j]*D[i]for i,j in ((0,1),(0,2),(1,2))]

def coeff_row(F,K):
    return [F.get((j,),K.zero)for j in range(F.degree()+1)] if F else []

def length_gcd(A,B,K):
    return len(univ_gcd(coeff_row(A,K),coeff_row(B,K)))-1

def penultimate_one_distinguished_fibres():
    P,s,r=ring("s,r",GF(p))
    f=ResidueRows(P)
    Q=f.hull(r,s)
    W=f.mul(Q,f.hull(P.one))
    A=f.ev(f.rt(r),s)
    box=[[f.M(W,i+j)for j in range(3)]for i in range(2)]+[f.delta(Q,r)]
    G=sum(((-1)**sum(q[i]>q[j]for i in range(3)for j in range(i+1,3))
           *prod(box[i][q[i]]for i in range(3))for q in permutations(range(3))),P.zero)
    assert (A.degree(r),A.degree(s),G.degree(r),G.degree(s))==(2,4,4,3)
    g=Poly.from_dict({e:int(v)for e,v in A.resultant(G).items()},a,modulus=p)
    parts=g.factor_list()[1]
    assert g.degree()==22 and tuple(B.degree()for B,k in parts)==(1,5,16)
    assert all(k==1 and B.is_irreducible for B,k in parts)
    for B,_ in parts:
        K=Ext(B.monic())
        r0=K.generator
        def at(F):
            return [sum((r0**i*K.convert(int(c))for (j,i),c in F.items()if j==n),K.zero)
                    for n in range(F.degree(s)+1)]
        U,V=at(A),at(G)
        assert U[-1] and V[-1]
        S=univ_gcd(U,V)
        assert len(S)==2 and S[1]==K.one
        s0=-S[0]
        assert not any(sum((v*s0**j for j,v in enumerate(row)),K.zero)for row in (U,V))
        yield K,r0,s0,B.degree()

def penultimate_one_distinguished():
    counts=[]
    for K,r0,s0,n in penultimate_one_distinguished_fibres():
        P,w=ring("w",K)
        f=ResidueRows(P)
        z,e=P.zero,P.one
        r,s=e*r0,e*s0
        Q=f.hull(r,s)
        Pr=f.ev(f.rt(r),r)
        def inv(C):
            assert C and C.degree()==0
            return C[(0,)].inverse()
        Pr_inv=inv(Pr)
        assert (r-s)*(r-e)*(s-e)
        # Labelled second: literal Cramer and actual strict third.
        f1=f.ev(f.mu(Q),s)
        f1_inv=inv(f1)
        y=f.ev(f.mu([z]+Q),s)*f1_inv
        beta=f.ev(f.mu(f.hull(y,s)),s)*f1_inv
        A=[f.M(f.hull(r,s,e,y),i)for i in range(3)]
        Qe=f.mul(Q,f.hull(e))
        C=[f.M(f.hull(s,e,y),i)-r**i*(r-s)*(r-e)*(r-y)*Pr_inv-beta*f.M(Qe,i)
           for i in range(3)]
        d=inv(A[0]*C[1]-A[1]*C[0])
        h0=(A[0]*C[2]-A[2]*C[0])*d
        pi=(A[1]*C[2]-A[2]*C[1])*d
        H=w*w-w*h0+pi
        Dy=f.M(f.mul(Qe,[pi,-h0,e]))
        Dw=A[1]-(h0-w)*A[0]
        g=f.mu(f.hull(r,s,y))
        Qy,Qw=f.ev(Q,y),f.ev(Q,w)
        difference=Dw*Qy*f.ev(g,w)-Dy*Qw*f.ev(g,y)
        for j,k in ((r,s),(s,r)):
            scale=Dy*f.ev(f.mu(f.hull(y,k)),s)*f1_inv*inv(j-k)
            difference+=scale*(Qw*(y-k)-Qy*(w-k))*f.ev(g,j)
        assert H.degree()==2 and length_gcd(H,difference,K)==0
        # Labelled third: identical H(j) cancellation for both true reads.
        W=f.hull(e,w)
        A0,A1,A2=[f.M(f.mul(Q,W),i)for i in range(3)]
        D=A1*A1-A0*A2
        f0=f.ev(f.mu([z]+Q),s)
        def theta(j):
            return (A0*j-A1)*f0+(A2-A1*j)*f1
        core=(A0*f0-A1*f1)*A0
        gamma=f.M(f.mul(f.hull(s),W))-f.ev(W,r)*(r-s)*Pr_inv
        H3=core+theta(r)*gamma+f.ev(f.mu(f.hull(s)),s)*D
        th=theta(s)
        tn=f.M(f.mul(f.hull(r),W))*th+core+f.ev(f.mu(f.hull(r)),s)*D
        assert H3.degree()==2 and length_gcd(H3,th,K)==0
        data=forms(K,r0,0,K.one,False,nodes=(r0,s0),ratio_free_fourth=True)
        F,dg=data[1][0]
        cleared=sum(((-w)**i*tn**k*th**(dg-k)*c for (i,j,k),c in F.items()),z)
        assert length_gcd(H3,cleared,K)==0
        # Labelled fourth: only here use the three extra chronological rows.
        one_outside_rank(K,data,s0,True)
        counts.append(n)
    assert counts==[1,5,16]
    print("Paid first-old kernel, penultimate 1, distinguished terminal:",
          "old degree 22 (1,5,16); both quadratic lifts coprime, c rank3/jet2/rank24.",flush=True)

def penultimate_one_outside_old_factors():
    P,s,r=ring("s,r",GF(p))
    f=ResidueRows(P)
    Q=f.hull(r,s)
    t=symbols("T")
    def sample(t0):
        T=P.one*t0
        A=f.rt(T)
        lead=int(A[-1].get((0,0),0))
        if not lead:
            return None
        B=sum((sum((s**j*r**(n-1-j)for j in range(n)),P.zero)*A[n]
               for n in range(1,5)),P.zero)
        R=Poly.from_list([int(F.get((0,0),0))for F in A[::-1]],t,modulus=p)
        row=[]
        for C in f.endpoint_minors(Q,T,P.one):
            assert B.degree(s)==3 and B.degree(r)<=3 and C.degree(r)<=2 and C.degree(s)<=2
            if not C:
                row.append(0)
                continue
            H0=B.resultant(C)*pow(lead,2-C.degree(s),p)
            H=Poly.from_dict({e:int(c)for e,c in H0.items()},t,modulus=p)
            assert H.degree()<=12
            row.append(int(R.resultant(H))*pow(lead,12-H.degree(),p)%p if H else 0)
        return row
    F=[Poly(0,t,modulus=p)for _ in range(3)]
    N=Poly(1,t,modulus=p)
    count=0
    for e in range(p):
        values=sample(e)
        if values is None:
            continue
        inv=inv0(int(N.eval(e)))
        F=[A+N*((b-int(A.eval(e)))*inv%p)for A,b in zip(F,values)]
        N*=Poly(t-e,t,modulus=p)
        count+=1
        if count==65:
            break
    assert count==65
    assert [A.degree()for A in F]==[64,64,64]
    assert [int(A.LC())%p for A in F]==[106,948,777]
    common=F[0].gcd(F[1]).gcd(F[2])
    parts=common.factor_list()[1]
    assert common.degree()==52 and tuple((B.degree(),k)for B,k in parts)==((1,2),(1,2),(2,8),(5,2),(11,2))
    assert all(B.is_irreducible for B,k in parts)
    return parts

def penultimate_one_outside_fibre(K,T0):
    P,s,r=ring("s,r",K)
    f=ResidueRows(P)
    z,e=P.zero,P.one
    T=e*T0
    A=trim([v.get((0,0),K.zero)for v in f.rt(T)])
    n=len(A)-1
    assert n in (3,4)
    lc=A[-1]
    R=f.ev([e*(v/lc)for v in A],r)
    B=sum((sum((s**j*r**(k-1-j)for j in range(k)),z)*(A[k]/lc)
           for k in range(1,n+1)),z)
    def rem(H):
        return H.rem(B).rem(R)
    idx=[(i,j)for i in range(n-1)for j in range(n)]
    dim=len(idx)
    def ideal(rows):
        H=[]
        for F0 in rows:
            F0=rem(F0)
            for v in idx:
                M0=rem(F0.mul_monom(v))
                H.append([M0.get(t,K.zero)for t in idx])
        return rank(K,H)
    Q=f.hull(r,s)
    C=f.endpoint_minors(Q,T,e)
    k=ideal(C)
    if n==3:
        # The quartic leading coefficient is zero, the cubic is a unit.
        # If one old clock reduces to infinity, use the linear hull instead.
        g=A
        for H in f.endpoint_minors(f.hull(s),T,e):
            assert not H or H.degree(r)==0
            W=[H.get((j,0),K.zero)for j in range(H.degree(s)+1)] if H else []
            g=univ_gcd(g,W)
        assert len(g)==1 and k==dim==6
        return n,k,dim,dim
    W=f.mul(Q,f.hull(T,e))
    A0,A1,A2=[f.M(W,i)for i in range(3)]
    f0r,f1r=f.ev(f.mu([z]+Q),r),f.ev(f.mu(Q),r)
    f0s,f1s=f.ev(f.mu([z]+Q),s),f.ev(f.mu(Q),s)
    nr,ns=f.ev(f.mu(f.hull(r)),r),f.ev(f.mu(f.hull(r)),s)
    Thrs=(A0*s-A1)*f0r+(A2-s*A1)*f1r
    Thss=(A0*s-A1)*f0s+(A2-s*A1)*f1s
    cut0=nr*Thss-ns*Thrs-A0*(f0r*f1s-f0s*f1r)
    # Clear the actual labelled-second case in the old variables; y=yn/Y,
    # w=wn/Wd. Neither leading denominator is divided in the residue field.
    yn,Y=f0r,f1r
    wn,Wd=A2*Y-A1*yn,A1*Y-A0*yn
    dy=A1*Wd-A0*wn
    rho=f.mu(f.mul([-yn,Y],Q))
    Qy,Qw=f.evh(Q,yn,Y,2),f.evh(Q,wn,Wd,2)
    rhoy,rhow=f.evh(rho,yn,Y,4),f.evh(rho,wn,Wd,4)
    def part(j,b):
        g=f.ev(f.mu(f.mul([-yn,Y],f.hull(b))),r)
        return g*(Qw*(yn-b*Y)*Y-Qy*(wn-b*Wd)*Wd)*f.ev(rho,j)
    cut1=(r-s)*(Y*Qy*rhow-dy*Qw*rhoy)+dy*(part(r,s)-part(s,r))
    v0,v1=ideal([*C,cut0]),ideal([*C,cut1])
    assert (dim,k,v0,v1)==(12,10,12,12)
    return n,k,v0,v1

def penultimate_one_outside():
    parts=penultimate_one_outside_old_factors()
    receipts=[]
    for B,k in parts:
        K=Ext(B.monic())
        receipts.append((B.degree(),k,penultimate_one_outside_fibre(K,K.generator)))
    assert receipts==[(1,2,(4,10,12,12)),(1,2,(4,10,12,12)),(2,8,(3,6,6,6)),
                      (5,2,(4,10,12,12)),(11,2,(4,10,12,12))]
    print("Paid first-old kernel, penultimate 1, outside terminal:",
          "old degree 64, residue gcd 52;",
          "four (10,12,12) pair quotients; one cubic pole with gcd0 companions and rank6.",flush=True)

def support_one_penultimate_one():
    penultimate_one_distinguished()
    penultimate_one_outside()


def short_det(rows,z):
    n=len(rows)
    return sum(((-1)**sum(q[i]>q[j]for i in range(n)for j in range(i+1,n))
                *prod(rows[i][q[i]]for i in range(n))for q in permutations(range(n))),z)

def old_projection(F):
    return Poly.from_dict({(q[-1],):int(c)for q,c in F.items()},a,modulus=p)

def both_endpoint_old_polynomials(f,r,s):
    rt,rs=f.rt(r),f.rt(s)
    A=f.ev(rt,s)
    Pr=f.ev(rt,r)
    Vr=[f.o*a+r*b for a,b in zip(*VB)]
    v=f.ev(Vr,r)
    rsr=f.ev(rs,r)
    p1=(f.ev(rs,s)*v-rsr*f.ev(Vr,s)).exquo(s-r)
    alc=old_projection({(j,):c for (i,j),c in A.items()if i==4})
    V0=old_projection(v)
    assert A.degree(s)==4 and rsr.degree(s)==2 and V0.degree()==5
    # If V_r(r)=0 the actual penultimate model forces R_s(r)=0.
    assert V0.gcd(alc).degree()==V0.gcd(old_projection(A.resultant(rsr))).degree()==0
    return A,Pr,v,p1,alc,rt,Vr

def old_fibre_eval(F,K,r0,s):
    return [sum((r0**j*K.convert(int(c))for (i,j),c in F.items()if i==n),K.zero)
            for n in range(F.degree(s)+1)]

def support_one_fourth_both_distinguished():
    P,s,r=ring("s,r",GF(p))
    f=ResidueRows(P)
    z,e=P.zero,P.one
    A,Pr,v,p1,alc,rt,Vr=both_endpoint_old_polynomials(f,r,s)
    def sdiff(H):
        return (f.ev(H,s)-f.ev(H,r)).exquo(s-r)
    DR,DV=sdiff(rt),sdiff(Vr)
    shift=(p1-v*DR+A*DV).exquo(s-r)
    Qr,Qs,Q0=f.hull(e,r),f.hull(e,s),f.hull(e,r,s)
    kr,ks=(s-e)*v,(r-s)*(r-e)
    Br,Bs,C0,Dr,Ds=[],[],[],[],[]
    for i in range(4):
        mu=f.mu([z]*i+[e])
        Br.append(p1*f.M(Qr,i)-kr*s**i)
        Bs.append(Pr*f.M(Qs,i)-ks*r**i)
        C0.append(f.M(Q0,i))
        Dr.append(p1*f.M(f.mul(Qr,mu))-kr*f.ev(mu,s))
        Ds.append(Pr*f.M(f.mul(Qs,mu))-ks*f.ev(mu,r))
    Hr,Hs=[short_det([Br,Bs,C0,U],z)for U in (Dr,Ds)]
    assert [(B.degree(r),B.degree(s))for B in (A,Hr,Hs)]==[(2,4),(16,11),(17,7)]
    Fr,Fs=old_projection(A.resultant(Hr)),old_projection(A.resultant(Hs))
    g=Fr.gcd(Fs)
    parts=g.factor_list()[1]
    assert (Fr.degree(),Fs.degree(),g.degree())==(86,82,30)
    assert g.gcd(alc).degree()==0
    assert tuple((B.degree(),k)for B,k in parts)==((1,2),(1,3),(1,3),(1,3),(1,3),(2,2),(2,3),(3,2))
    assert all(B.is_irreducible for B,k in parts)
    difs=[((r-e)*r**i-(s-e)*s**i).exquo(r-s)for i in range(6)]
    receipts=[]
    for f0,_ in parts:
        K=Ext(f0.monic())
        W,b=ring("b",K)
        zz,rr=W.zero,W.one*K.generator
        def at(F):
            return sum((rr**j*b**i*K.convert(int(c))for (i,j),c in F.items()),zz)
        S0=univ_gcd(coeff_row(at(A),K),coeff_row(at(Hr),K))
        S0=univ_gcd(S0,coeff_row(at(Hs),K))
        n=len(S0)-1
        assert n in (1,3)
        S=sum((b**j*c for j,c in enumerate(S0)),zz)
        def red(Q):
            return Q.rem(S)
        dr,pq,vq,sh=(red(at(H))for H in (DR,p1,v,shift))
        assert all(len(univ_gcd(S0,coeff_row(H,K)))==1 for H in (dr,pq,vq))
        seq=[]
        for i,L in enumerate(difs):
            p0=dr*pq*K.convert((mom[i+1]-mom[i])%p)-vq*dr*at(L)+(rr-1)*rr**i*sh
            seq.append(red(p0))
        U,V,W0=seq[:4],seq[1:5],seq[2:6]
        D=[seq[i+1]*inv0(i+1)-seq[i]for i in range(4)]
        E=[seq[i+2]*inv0(i+1)-seq[i+1]for i in range(4)]
        gg=S0
        for H in (D,E):
            gg=univ_gcd(gg,coeff_row(red(short_det([U,V,W0,H],zz)),K))
        before=len(gg)-1
        for i in range(4):
            I=[j for j in range(4)if j!=i]
            pA,pB,pC=[red(short_det([[x[j]for j in I]for x in (H,D,E)],zz))for H in (U,V,W0)]
            gg=univ_gcd(gg,coeff_row(red(pB*pB-pA*pC),K))
        assert len(gg)==1
        receipts.append((n,before))
    assert receipts==[(1,0),(3,3),(3,3),(3,3),(3,3),(1,0),(3,3),(1,0)]
    print("Paid first-old kernel, fourth live 1, both distinguished endpoints:",
          "old padded degrees 86/82, gcd30; separate V=0 coprime;",
          "3 normalized diagonal and 5 Pluecker fibres, all excluded.",flush=True)


def ratio_free_both_all_slots():
    P,s,r=ring("s,r",GF(p))
    f=ResidueRows(P)
    z,e=P.zero,P.one
    A,Pr,v,p1,alc,_,_=both_endpoint_old_polynomials(f,r,s)
    Q,Qr,Qs=f.hull(r,s),f.hull(r),f.hull(s)
    Dr,Ds,Dq=[],[],[]
    Ur0,Ur1,Us0,Us1,K0,K1=[],[],[],[],[],[]
    for i in range(4):
        H=f.mu([z]*i+[e])
        Dr.append(p1*f.M(f.mul(Qr,H))-v*f.ev(H,s))
        Ds.append(Pr*f.M(f.mul(Qs,H))-(r-s)*f.ev(H,r))
        Dq.append(f.M(f.mul(Q,H)))
        for j,B1,B2,C in ((i,Ur0,Us0,K0),(i+1,Ur1,Us1,K1)):
            B1.append(p1*f.M(Qr,j)-v*s**j)
            B2.append(Pr*f.M(Qs,j)-(r-s)*r**j)
            C.append(f.M(Q,j))
    Ur0,Ur1,Us0,Us1,K0,K1=[short_det([Dr,Ds,Dq,X],z)for X in (Ur0,Ur1,Us0,Us1,K0,K1)]
    Fr,Fs=K1*Ur0-K0*Ur1,K1*Us0-K0*Us1
    assert [(B.degree(r),B.degree(s))for B in (A,Fr,Fs)]==[(2,4),(28,17),(28,14)]
    Xr,Xs=old_projection(A.resultant(Fr)),old_projection(A.resultant(Fs))
    assert (Xr.degree(),Xs.degree())==(146,140)

    # Exact reduction of the raw degree-three reproducing kernel.
    M4=[[mom[i+j]for j in range(4)]for i in range(4)]
    den4=inv0(short_det(M4,0))
    inv4=[[(-1)**(i+j)*den4*short_det([[M4[k][l]for l in range(4)if l!=i]
                                       for k in range(4)if k!=j],0)%p
           for j in range(4)]for i in range(4)]
    assert all(sum(M4[i][k]*inv4[k][j]for k in range(4))%p==(i==j)
               for i in range(4)for j in range(4))
    chi=sum((r**i*s**j*inv4[i][j]for i in range(4)for j in range(4)),z)
    C0=Pr-sum((r**(i+j)*inv4[i][j]for i in range(4)for j in range(4)),z)
    B,C=old_projection(Pr),old_projection(C0)
    assert B.degree()==C.degree()==6 and B.gcd(C).degree()==0
    assert B.gcd(B.diff()).degree()==C.gcd(C.diff()).degree()==0
    assert Xr.gcd(Xs).monic()==(B**4*C**6).monic()
    assert (B*C).gcd(alc*old_projection(v)).degree()==0

    def ev(H,x,K):
        return sum((x**j*v for j,v in enumerate(H)),K.zero)
    diagonal,pairs=[],[]
    for F,k in B.factor_list()[1]:
        assert k==1 and F.is_irreducible
        K=Ext(F.monic())
        r0=K.generator
        A0=old_fibre_eval(A,K,r0,s)
        assert not ev(A0,r0,K)
        assert ev([K.convert(i)*v for i,v in enumerate(A0)if i],r0,K)
        diagonal.append(F.degree())
    for F,k in C.factor_list()[1]:
        assert k==1 and F.is_irreducible
        K=Ext(F.monic())
        r0=K.generator
        A0=old_fibre_eval(A,K,r0,s)
        H=old_fibre_eval(chi,K,r0,s)
        assert A0[-1] and H[-1] and ev(H,r0,K)
        D=[K.convert(i)*v for i,v in enumerate(H)if i]
        J=[K.zero]+[v*K.convert(inv0(i+1))for i,v in enumerate(H)]
        assert len(univ_gcd(H,D))==len(univ_gcd(H,J))==1
        assert len(univ_gcd(H,old_fibre_eval(p1,K,r0,s)))==1
        beta=A0[-1]/H[-1]
        extra=r0-beta.inverse()
        assert not ev(A0,extra,K) and ev(H,extra,K)
        assert any(ev(old_fibre_eval(F0,K,r0,s),extra,K)for F0 in (Fr,Fs))
        pairs.append(F.degree())
    assert diagonal==[1,2,3] and pairs==[1,1,1,1,2]
    print("Paid short kernel, both distinguished endpoints, all early orders:",
          "old 146/140; disjoint degree-six diagonal and kernel factors exhaust gcd60;",
          "3 simple diagonal and 5 kernel fibres, extra root and penultimate integral cut.",flush=True)


def support_one_outside_first_one():
    # The support clock is first and a distinguished clock is second.
    P,T,s=ring("T,s",GF(p))
    f=ResidueRows(P)
    R=f.rt(T)
    n,d=s*(s-2),2*(s-3)
    A=f.ev(R,s)
    B=sum((R[j]*d**(4-j)*sum((n**(j-1-k)*(s*d)**k for k in range(j)),P.zero)
           for j in range(1,5)),P.zero)-15*s*s*A
    assert (A.degree(T),B.degree(T),A.degree(s),B.degree(s))==(2,2,4,5)
    X=symbols("s")
    projection=Poly.from_dict({t:int(c)for t,c in A.resultant(B).items()},X,modulus=p)
    parts=projection.factor_list()[1]
    assert projection.degree()==18 and [(g.degree(),k)for g,k in parts]==[(7,1),(11,1)]
    assert all(projection.eval(x)for x in (0,1,3,4))
    for g,k in parts:
        assert g.is_irreducible
        K=Ext(g.monic())
        ss=K.generator
        def tcoeff(F):
            return [sum((ss**j*K.convert(int(c))for (k,j),c in F.items()if k==i),K.zero)
                    for i in range(3)]
        ac,bc=tcoeff(A),tcoeff(B)
        assert ac[-1] and bc[-1]
        H=univ_gcd(ac,bc)
        assert len(H)==2
        tt=-H[0]
        rr=ss*(ss-K.convert(2))/(K.convert(2)*(ss-K.convert(3)))
        P,E=ring("e",K)
        z,o=P.zero,P.one
        f=ResidueRows(P)
        r,s,T=o*rr,o*ss,o*tt
        Q=f.hull(r,s)
        m=[f.M(f.mul(Q,f.hull(T)),j)for j in range(4)]
        d=f.delta(Q,T)
        def inv(F):
            assert F and F.degree()==0
            return F.LC.inverse()
        tau=(m[1]*d[1]-m[2]*d[0])*inv(m[0]*d[1]-m[1]*d[0])
        A0,A1,A2=[f.M(f.hull(r,s,T,tau),j)for j in range(3)]
        Dw=A1-A0
        w=(A2-A1)*inv(Dw)
        Dy=A1-w*A0
        rho=f.mu(f.hull(o,r,s))
        Qy,Qw=f.ev(Q,o),f.ev(Q,w)
        strict=Dw*Qy*f.ev(rho,w)-Dy*Qw*f.ev(rho,o)
        u=inv(f.ev(f.mu(Q),s))
        for j,k in ((r,s),(s,r)):
            comp=Dy*f.ev(f.mu(f.hull(o,k)),s)*u*inv(j-k)
            strict+=comp*(Qw*(o-k)-Qy*(w-k))*f.ev(rho,j)
        assert strict
    print("Paid first-old kernel, both endpoints outside, literal first one:",
          "old degree 18; fibres 7,11; two literal third cuts.",flush=True)


def support_one_outside_two_starts_row(r,s,d):
    d0,d1,d2=d
    return (-r*s*(r*s-2*r-s*s+4*s)*d0+(2*r*r*s-2*r*r+r*s*s-3*s**3+12*s*s)*d1
            -4*(r*s-r-s*s+3*s)*d2)


def support_one_outside_inner(g,T,s,r,two_starts):
    Q=g.hull(r,s)
    d=g.delta(Q,T)
    if two_starts:
        return support_one_outside_two_starts_row(r,s,d)
    return 2*(3*s-r)*(d[2]-d[1])-r*(2*s-r)*(d[1]-d[0])


def support_one_outside_projection(two_starts):
    P,s,r=ring("s,r",GF(p))
    f=ResidueRows(P)
    X=symbols("T")
    m,n,cap,lc0=(4,21,86,809)if two_starts else (2,15,58,482)
    def sample(t):
        T=P.one*t
        A=f.rt(T)
        a=[int(v.get((0,0),0))for v in A]
        lc=a[-1]
        if not lc:
            return None
        B=sum((sum((s**j*r**(i-1-j)for j in range(i)),P.zero)*A[i]
               for i in range(1,5)),P.zero)
        F=support_one_outside_inner(f,T,s,r,two_starts)
        assert B.degree(s)==3 and B.degree(r)<=3 and F.degree(s)<=m and F.degree(r)<=3
        if not F:
            return 0
        D=B.resultant(F)*pow(lc,m-F.degree(s),p)
        C=Poly.from_dict({t:int(c)for t,c in D.items()},X,modulus=p)
        assert C.degree()<=n
        A0=Poly.from_list(a[::-1],X,modulus=p)
        return int(A0.resultant(C))*pow(lc,n-C.degree(),p)%p if C else 0
    A=Poly(0,X,modulus=p)
    N=Poly(1,X,modulus=p)
    count=0
    for t in range(p):
        v=sample(t)
        if v is None:
            continue
        A+=N*((v-int(A.eval(t)))*inv0(int(N.eval(t)))%p)
        N*=Poly(X-t,X,modulus=p)
        count+=1
        if count==cap+1:
            break
    assert count==cap+1 and A.degree()==cap and int(A.LC())%p==lc0
    parts=A.factor_list()[1]
    L=Poly.from_list([int(RB[j][4])for j in (2,1,0)],X,modulus=p)
    assert L.gcd(A).degree()==2
    expected=(((1,1),(1,1),(2,16),(3,1),(4,1),(9,1),(36,1))if two_starts
              else ((1,1),(1,1),(2,8),(3,1),(4,1),(6,1),(27,1)))
    assert tuple((g.degree(),k)for g,k in parts)==expected
    assert all(g.is_irreducible for g,k in parts)
    return parts


def support_one_outside_fibre(K,T0,two_starts):
    P,s,r=ring("s,r",K)
    f=ResidueRows(P)
    z,o=P.zero,P.one
    T=o*T0
    A=trim([v.get((0,0),K.zero)for v in f.rt(T)])
    n=len(A)-1
    assert n in (3,4)
    Q=f.hull(r,s)
    d=f.delta(Q,T)
    F=support_one_outside_inner(f,T,s,r,two_starts)
    lc=A[-1]
    Ar=f.ev([o*(a/lc)for a in A],r)
    Bs=sum((sum((s**j*r**(k-1-j)for j in range(k)),z)*(A[k]/lc)
            for k in range(1,n+1)),z)
    idx=[(i,j)for i in range(n-1)for j in range(n)]
    def ideal(rows):
        matrix=[]
        for H in rows:
            H=H.rem(Bs).rem(Ar)
            for v in idx:
                C=H.mul_monom(v).rem(Bs).rem(Ar)
                matrix.append([C.get(t,K.zero)for t in idx])
        return rank(K,matrix)
    k=ideal([F])
    if n==3:
        def top(H,j,pad):
            assert H and H.degree((s,r)[j])<=pad
            return [H.get((pad,i)if j==0 else (i,pad),K.zero)
                    for i in range(H.degree((r,s)[j])+1)]
        Sr=univ_gcd(A,top(F,1,3))
        Ss=univ_gcd(A,top(F,0,4 if two_starts else 2))
        assert len(Sr)==len(Ss)==1 and k==6
        return (3,k)
    if two_starts:
        Y,t=d[1]-d[0],d[2]-d[1]
        D=d[1]*d[1]-d[0]*d[2]
        f0,f1=f.ev(f.mu([z]+Q),r),f.ev(f.mu(Q),r)
        Lh=f.mul(f.hull(o),[-t,Y])
        def theta(j):
            return f0*(j*d[0]-d[1])+f1*(d[2]-j*d[1])
        th_r,th_s=theta(r),theta(s)
        Lr,Ls=(f.ev(f.mu(f.mul(f.hull(j),Lh)),r)for j in (s,r))
        tests=[]
        for yn,zn in ((Y,t),(t,Y)):
            Dy,Dz=Y*d[1]-zn*d[0],Y*d[1]-yn*d[0]
            rho=f.mu(f.mul([-yn,Y],Q))
            Qy,Qz=f.evh(Q,yn,Y,2),f.evh(Q,zn,Y,2)
            hy,hz=f.evh(rho,yn,Y,4),f.evh(rho,zn,Y,4)
            V=(Qz*(yn-s*Y)-Qy*(zn-s*Y))*f.ev(rho,r)
            W=(Qz*(yn-r*Y)-Qy*(zn-r*Y))*f.ev(rho,s)
            C=(r-s)*th_r*th_s*(Dz*Qy*hz-Dy*Qz*hy)-Y**3*D*(th_s*Lr*V-th_r*Ls*W)
            tests.append(ideal([F,C]))
        assert (k,*tests)==(11,12,12)
        return (4,k,*tests)
    Y,yn=2*(3*s-r),r*(2*s-r)
    rho=f.mu(f.mul([-yn,Y],Q))
    Q1,Qy=f.ev(Q,o),f.evh(Q,yn,Y,2)
    hy,h1=f.evh(rho,yn,Y,4),f.ev(rho,o)
    dy,dw=d[1]-d[0],Y*d[1]-yn*d[0]
    f1=f.ev(f.mu(Q),r)
    def part(j,q):
        return (f.ev(f.mu(f.mul([-yn,Y],f.hull(q))),r)
                *(Q1*(yn-q*Y)*Y-Qy*(1-q))*f.ev(rho,j))
    C=(r-s)*f1*(Y*dw*Qy*h1-dy*Q1*hy)+Y*dy*(part(r,s)-part(s,r))
    k2=ideal([F,C])
    assert (k,k2)==(11,12)
    return (4,k,k2)


def support_one_outside_coefficient_check():
    # Expand the true third/fourth row at their fixed, physical s.
    from sympy.polys.domains import QQ
    P,r,s,d0,d1,d2=ring("r,s,d0,d1,d2",QQ)
    d=(d0,d1,d2)
    def f0(j,k):
        return j**3*(2*k-j)/12
    def f1(j,k):
        return j**2*(3*k-j)/6
    def theta(j,k):
        return f0(j,k)*(s*d0-d1)+f1(j,k)*(d2-s*d1)
    nr,ns=-r*r/2,s*s/2-r*s-s+r
    bracket=nr*theta(s,r)-ns*theta(r,s)-d0*(f0(r,s)*f1(s,r)-f0(s,r)*f1(r,s))
    assert 24*bracket==r*r*(r-s)*support_one_outside_two_starts_row(r,s,d)


def support_one_both_endpoints_outside():
    support_one_outside_coefficient_check()
    support_one_outside_first_one()
    for early in (False,True):
        counts=[]
        for g,k in support_one_outside_projection(early):
            K=Ext(g.monic())
            counts.append(support_one_outside_fibre(K,K.generator,early))
        expected=(4,11,12,12)if early else (4,11,12)
        assert counts==[expected]*2+[(3,6)]+[expected]*4
        if early:
            print("Paid first-old kernel, both endpoints outside, two initial outside:",
                  "old degree 86; six ranks 11/12/12 and one cubic rank6;",
                  "both infinity gcds 0.",flush=True)
        else:
            print("Paid first-old kernel, both endpoints outside, literal third one:",
                  "old degree 58; six ranks 11/12 and one cubic rank6;",
                  "both infinity gcds 0.",flush=True)



def support_one_dist_terminal_span(third=False):
    P,e,s,r=ring("e,s,r",GF(p))
    f=ResidueRows(P)
    z,o=P.zero,P.one
    Qe=f.hull(r,s,e)
    G=short_det([[f.M(Qe,i+j)for j in range(3)]for i in range(2)]
                +[f.delta(f.hull(r,s),r)],z)
    R=f.rt(r)
    A,b=f.ev(R,s),f.ev(R,r)
    assert (G.degree(e),G.degree(s),G.degree(r))==(2,3,4)
    assert (A.degree(s),A.degree(r))==(4,2)
    K=[f.mu([z]*i+[o])for i in range(4)]
    D=[b*f.M(f.mul(f.hull(e),U))-(r-e)*f.ev(U,r)for U in K]
    W=[f.M(f.mul(f.hull(e,r),U))for U in K]
    Ys=[f.ev(U,s)for U in K]
    H=[]
    if third:
        F=short_det([D,W,Ys,[s**i for i in range(4)]],z).exquo(s**2)
        assert (F.degree(e),F.degree(s),F.degree(r))==(2,4,6)
        H=[G.resultant(F)]
        expected_inner,expected_outer=(14,20),[(108,530)]
    else:
        for j in range(2):
            E=[b*f.M(f.hull(s,e),i+j)-(r-e)*(r-s)*r**(i+j)for i in range(4)]
            F=short_det([E,D,W,Ys],z)
            assert (F.degree(e),F.degree(s),F.degree(r))==(3,5,12)
            H.append(G.resultant(F))
        expected_inner,expected_outer=(19,36),[(182,438),(182,770)]
    assert all((U.degree(0),U.degree(1))==expected_inner for U in H)
    As=A.drop(e)
    outer=[old_projection(As.resultant(U))for U in H]
    assert [(F.degree(),int(F.LC())%p)for F in outer]==expected_outer
    # Same degree-three reproducing kernel as in the both-distinguished proof.
    M4=[[mom[i+j]for j in range(4)]for i in range(4)]
    inv=inv0(short_det(M4,0))
    C=[[(-1)**(i+j)*inv*short_det([[M4[k][l]for l in range(4)if l!=i]
                                  for k in range(4)if k!=j],0)%p for j in range(4)]for i in range(4)]
    assert all(sum(M4[i][k]*C[k][j]for k in range(4))%p==(i==j)
               for i in range(4)for j in range(4))
    chi=sum((r**i*s**j*C[i][j]for i in range(4)for j in range(4)),z)
    B,c=[old_projection(V)for V in (b,b-chi.compose(s,r))]
    V=f.ev([o*u+r*v for u,v in zip(*VB)],r)
    assert B.degree()==c.degree()==6 and B.gcd(c).degree()==0
    assert B.gcd(B.diff()).degree()==c.gcd(c.diff()).degree()==0
    assert (B*c).gcd(old_projection(R[-1]*V)).degree()==0
    if third:
        # s² is an actual physical unit in this chronology and nonzero at
        # every local factor centre by the checked constant coefficient.
        assert (B*c).gcd(old_projection(R[0])).degree()==0
        tail=outer[0].exquo(B**5*c**6)
        assert tail.degree()==42 and tail.gcd(B*c).degree()==0
    else:
        assert outer[0].gcd(outer[1]).monic()==(B**10*c**6).monic()
    G1=G.diff(e).compose(e,r)
    Gr=G.compose(e,r)
    counts=[]
    for diagonal,Z in ((True,B),(False,c)):
        degrees=[]
        for U,k in Z.factor_list()[1]:
            assert k==1 and U.is_irreducible
            K=Ext(U.monic()); rr=K.generator
            def at(F,h=0):
                return [sum((K.convert(int(v))*rr**l for (q,i,l),v in F.items()if q==h and i==j),K.zero)
                        for j in range(F.degree(s)+1)]
            def ev(L,x):
                return sum((v*x**i for i,v in enumerate(L)),K.zero)
            def diff(L):
                return [K.convert(i)*v for i,v in enumerate(L)if i]
            A0=at(A)
            assert len(A0)==5 and A0[-1] and len(univ_gcd(A0,diff(A0)))==1
            if diagonal:
                assert not ev(A0,rr)
                # Synthetic division by the exact diagonal linear factor.
                S=[A0[-1]]
                for v in A0[-2:0:-1]:
                    S.insert(0,v+rr*S[0])
                assert len(univ_gcd(S,at(G1)))==1 and len(univ_gcd(S,at(Gr)))==4
            else:
                X=at(chi)
                assert len(X)==4 and X[-1] and ev(X,rr)
                JX=[K.zero]+[K.convert(inv0(i+1))*v for i,v in enumerate(X)]
                assert len(univ_gcd(X,JX))==1
                assert len(univ_gcd(X,at(G,2)))==1
                extra=rr-X[-1]/A0[-1]
                assert not ev(A0,extra)
                assert ev(X,extra)
                vals=[ev(at(P.from_dict({(0,*t):v for t,v in U0.items()})),extra)for U0 in H]
                assert any(vals)
            degrees.append(U.degree())
        counts.append(degrees)
    assert counts==[[1,2,3],[1,1,1,1,2]]
    if not third:
        print("Paid first-old kernel, distinguished terminal and distinguished fourth live:",
              "182/182, gcd96=b^10 c^6; three diagonal and five conductor fields;",
              "extra s roots and actual fourth primitive cut.",flush=True)
        return
    deg=[]
    for T,k in tail.factor_list()[1]:
        assert k==1 and T.is_irreducible
        K=Ext(T.monic())
        rr=K.generator
        def at_s(F):
            return [sum((K.convert(int(v))*rr**l for (i,l),v in F.items()if i==j),K.zero)
                    for j in range(F.degree(0)+1)]
        A0=at_s(As)
        assert A0[-1]
        S=univ_gcd(A0,at_s(H[0]))
        assert len(S)==2
        ss=-S[0]
        def at_e(F):
            return [sum((K.convert(int(v))*rr**l*ss**i for (q,i,l),v in F.items()if q==j),K.zero)
                    for j in range(F.degree(e)+1)]
        g0,d0=at_e(G),at_e(F)
        assert g0[-1] and d0[-1]
        E=univ_gcd(g0,d0)
        assert len(E)==2
        support_one_dist_terminal_actual_third(K,rr,ss,-E[0])
        support_one_dist_terminal_actual_second(K,rr,ss,-E[0])
        deg.append(T.degree())
    assert deg==[1,7,34]
    print("Paid first-old kernel, distinguished terminal and distinguished third live:",
          "108, exact b^5 c^6 deflation; regular fibres 1/7/34;",
          "three common-w gcd0, three literal-one exclusions and five conductor cuts.",flush=True)


def support_one_dist_terminal_actual_third(K,rr,ss,ee):
    P,w=ring("w",K)
    f=ResidueRows(P)
    z,o=P.zero,P.one
    r,s,e=(o*x for x in (rr,ss,ee))
    b=f.ev(f.rt(r),r)
    assert b and s and (r-s)*(e-r)*(e-s)
    Q=f.hull(r,s)
    W=f.hull(e,w)
    QW=f.mul(Q,W)
    A0,A1,A2=[f.M(QW,j)for j in range(3)]
    f0,f1=s*(2*r-s)*inv0(12),(3*r-s)*inv0(6)
    th=f0*(r*A0-A1)+f1*(A2-r*A1)
    C=b*(f0*A0*A0-f1*A0*A1-(A1*A1-A0*A2)*inv0(2))
    C+=(b*f.M(f.mul(f.hull(s),W))-(r-s)*f.ev(W,r))*th
    M=[f.mu([z]*i+[o])for i in range(4)]
    alpha=r-e
    H=[b*f.M(f.hull(s,e),i+1)-alpha*(r-s)*r**(i+1)
       -w*(b*f.M(f.hull(s,e),i)-alpha*(r-s)*r**i)for i in range(4)]
    D=[b*f.M(f.mul(f.hull(e),V))-alpha*f.ev(V,r)for V in M]
    E=short_det([H,D,[f.ev(V,s)for V in M],[s**i for i in range(4)]],z)
    assert C.degree()==2 and E.degree()==1 and length_gcd(C,E,K)==0


def support_one_dist_terminal_actual_second(K,rr,ss,ee):
    P,unused=ring("v",K)
    f=ResidueRows(P)
    o=P.one
    r,s,e=(o*x for x in (rr,ss,ee))
    b=f.ev(f.rt(r),r)
    def inv(U):
        assert U and U.degree()==0
        return U.LC.inverse()
    y=s*(2*r-s)*inv(2*(3*r-s))
    for H in (f.hull(s,s*inv0(3)),f.hull(P.zero,s,s*inv0(2))):
        rho=f.mu(H)
        assert not f.ev(H,s) and not f.ev(rho,s)
        d=b*f.M(f.mul(f.hull(e),rho))-(r-e)*f.ev(rho,r)
        if d:
            n=b*f.M(f.mul(f.hull(e),rho),1)-(r-e)*r*f.ev(rho,r)
            v=n*inv(d)
            break
    else:
        assert False,"no paid fourth-clock pivot"
    V=f.hull(r,s,e,y,v)
    w=f.M(V,1)*inv(f.M(V))
    assert (y-o)*(v-o)*(w-o)



def support_one_distinguished_terminal_all_slots():
    support_one_dist_terminal_span(True)
    support_one_dist_terminal_span(False)

def support_one_outside_terminal_forms():
    P,s,r,e=ring("s,r,e",GF(p))
    f=ResidueRows(P)
    z,o=P.zero,P.one
    R=f.rt(e)
    A=f.ev(R,r)
    B=(f.ev(R,s)-A).exquo(s-r)
    V=[o*u+e*v for u,v in zip(*VB)]
    Vs=f.ev(V,s)
    Nr=f.ev(f.rt(r),r)*Vs-f.ev(f.rt(r),s)*f.ev(V,r)
    a=(r-e)*Vs
    P0=Nr.exquo(r-s)
    K=[f.mu([z]*i+[o])for i in range(4)]
    Y=[Nr*f.M(f.mul(f.hull(e),U))-a*f.ev(U,r)for U in K]
    Z=[f.M(f.mul(f.hull(e,r),U))for U in K]
    U=[f.ev(J,s)for J in K]
    D=short_det([Y,Z,U,[s**i for i in range(4)]],z).exquo(s*s*(r-s))
    F=[]
    for j in range(2):
        E=[P0*f.M(f.hull(s,e),i+j)-a*r**(i+j)for i in range(4)]
        F.append(short_det([E,Y,Z,U],z).exquo(r-s))
    assert [(H.degree(s),H.degree(r),H.degree(e))for H in (A,B,D,*F)]==[
        (0,4,2),(3,3,2),(7,5,3),(11,10,5),(11,10,5)]
    M4=[[mom[i+j]for j in range(4)]for i in range(4)]
    inv=inv0(short_det(M4,0))
    C=[[(-1)**(i+j)*inv*short_det([[M4[k][l]for l in range(4)if l!=i]
                                 for k in range(4)if k!=j],0)%p for j in range(4)]for i in range(4)]
    assert all(sum(M4[i][k]*C[k][j]for k in range(4))%p==(i==j)
               for i in range(4)for j in range(4))
    chi=sum((e**i*s**j*C[i][j]for i in range(4)for j in range(4)),z)
    b=f.ev(R,e)
    return P,A,B,[D,*F],R,b,b-chi.compose(s,e),chi,Vs,f.ev(V,e),Nr,a


def support_one_outside_terminal_norms(A,B,rows):
    Q,s,r=ring("s,r",GF(p))
    X=symbols("a")
    caps=(164,274,274)
    outputs=[Poly(0,X,modulus=p)for H in rows]
    N=Poly(1,X,modulus=p)
    count=0
    for t in range(p):
        tp=[pow(t,j,p)for j in range(6)]
        def at(F):
            P={}
            for (i,j,k),c in F.items():
                P[i,j]=P.get((i,j),Q.domain.zero)+c*tp[k]
            return Q.from_dict({u:v for u,v in P.items()if v})
        B0=at(B)
        if not B0 or B0.degree(s)<3:
            continue
        lc=int(B0[3,0])
        A0=Poly.from_dict({(j,):int(c)for (i,j),c in at(A).items()},X,modulus=p)
        assert A0.degree()==4 and int(A0.LC())%p==lc
        scale=inv0(int(N.eval(t)))
        for j,(F,m,n,cap)in enumerate(zip(rows,(7,11,11),(36,63,63),caps)):
            if count>cap:
                continue
            D0=at(F)
            value=0
            if D0:
                d=D0.degree(s)
                assert d<=m
                # Always use a nonswapping PRS order; convert to the prescribed
                # Sylvester order before padding the dropped degree.
                H=D0.resultant(B0)*(-1 if (3*d)%2 else 1)if d>3 else B0.resultant(D0)
                H=H*pow(lc,m-d,p)
                H0=Poly.from_dict({u:int(v)for u,v in H.items()},X,modulus=p)
                assert H0.degree()<=n
                if H0:
                    # The swap sign is always +1 for the quartic.
                    value=int(A0.resultant(H0))*pow(lc,n-H0.degree(),p)%p
            outputs[j]+=N*((value-int(outputs[j].eval(t)))*scale%p)
        N*=Poly(X-t,X,modulus=p)
        count+=1
        if count==max(caps)+1:
            break
    assert count==275
    assert [(F.degree(),int(F.LC())%p)for F in outputs]==[(164,868),(274,853),(274,333)]
    return outputs


def support_one_outside_terminal_pair_rows(f,r,s,A,rows):
    z,o=f.z,f.o
    K=f.R.domain
    n=len(A)-1
    A=[v/A[-1]for v in A]
    Ar=f.ev([o*v for v in A],r)
    B=sum((sum((r**j*s**(i-1-j)for j in range(i)),z)*A[i]for i in range(1,n+1)),z)
    idx=[(i,j)for i in range(n-1)for j in range(n)]
    M=[]
    for H in rows:
        U=H.rem(B).rem(Ar)
        for v in idx:
            C=U.mul_monom(v).rem(B).rem(Ar)
            M.append([C.get(t,K.zero)for t in idx])
    return M,idx


def support_one_outside_terminal_regular_point(K,rows,idx):
    # D generates a codimension-one ideal. Its annihilator with value 1 on
    # the constant monomial is the unique common point's evaluation vector.
    n=len(idx)
    M=[R+[K.zero]for R in rows]+[[K.one]+[K.zero]*(n-1)+[K.one]]
    for i in range(n):
        k=next(k for k in range(i,len(M))if M[k][i])
        M[i],M[k]=M[k],M[i]
        u=M[i][i].inverse()
        M[i]=[v*u for v in M[i]]
        for k in range(len(M)):
            if k!=i and M[k][i]:
                u=M[k][i]
                M[k]=[v-u*w for v,w in zip(M[k],M[i])]
    assert all(not R[-1]for R in M[n:])
    return M[idx.index((0,1))][-1],M[idx.index((1,0))][-1]


def support_one_outside_terminal_actual_cuts(K,rr,ss,ee,bb,aa):
    P,w=ring("w",K)
    f=ResidueRows(P)
    z,o=P.zero,P.one
    r,s,e,b,a=(o*u for u in (rr,ss,ee,bb,aa))
    assert b and s and (r-s)*(e-r)*(e-s)
    Q=f.hull(r,s)
    W=f.hull(e,w)
    QW=f.mul(Q,W)
    A0,A1,A2=[f.M(QW,j)for j in range(3)]
    f0,f1=s*(2*r-s)*inv0(12),(3*r-s)*inv0(6)
    th=f0*(r*A0-A1)+f1*(A2-r*A1)
    C=b*(f0*A0*A0-f1*A0*A1-(A1*A1-A0*A2)*inv0(2))
    C+=(b*f.M(f.mul(f.hull(s),W))-(r-s)*(r-w)*a)*th
    M=[f.mu([z]*i+[o])for i in range(4)]
    H=[b*(f.M(f.hull(s,e),i+1)-w*f.M(f.hull(s,e),i))-a*(r-s)*(r-w)*r**i
       for i in range(4)]
    D=[b*f.M(f.mul(f.hull(e),V))-a*f.ev(V,r)for V in M]
    E=short_det([H,D,[f.ev(V,s)for V in M],[s**i for i in range(4)]],z)
    assert C.degree()==2 and E.degree()==1 and length_gcd(C,E,K)==0
    def inv(U):
        assert U and U.degree()==0
        return U.LC.inverse()
    y=s*(2*r-s)*inv(2*(3*r-s))
    for H in (f.hull(s,s*inv0(3)),f.hull(z,s,s*inv0(2))):
        rho=f.mu(H)
        assert not f.ev(H,s) and not f.ev(rho,s)
        d=b*f.M(f.mul(f.hull(e),rho))-a*f.ev(rho,r)
        if d:
            n=b*f.M(f.mul(f.hull(e),rho),1)-a*r*f.ev(rho,r)
            v=n*inv(d)
            break
    else:
        raise AssertionError("no actual fourth-clock pivot")
    W=f.hull(r,s,e,y,v)
    u=f.M(W,1)*inv(f.M(W))
    assert (y-o)*(u-o)*(v-o)


def support_one_outside_terminal_fibre(K,fields,tag):
    _,_,_,rows,R,B,C,chi,Vs,Ve,Nr,a=fields
    Q,s,r=ring("s,r",K)
    f=ResidueRows(Q)
    z,o=Q.zero,Q.one
    ee=K.generator
    ep=[ee**i for i in range(6)]
    e=o*ee
    def lift(U):
        V={}
        for (i,j,k),v in U.items():
            V[i,j]=V.get((i,j),K.zero)+K.convert(int(v))*ep[k]
        return Q.from_dict({u:v for u,v in V.items()if v})
    def one(U,x):
        if not U:
            return []
        return [U.get((i,0)if x==s else (0,i),K.zero)for i in range(U.degree(x)+1)]
    A=trim([V.get((0,0),K.zero)for V in f.rt(e)])
    assert len(A)==(4 if tag=="ell" else 5)
    assert len(univ_gcd(A,[K.convert(i)*v for i,v in enumerate(A)if i]))==1
    F=[lift(U)for U in rows]
    if tag=="b":
        assert not f.ev([o*x for x in A],e)
        H=[A[-1]]
        for v in A[-2:0:-1]:
            H.insert(0,v+ee*H[0])
        A=H
    if tag=="c":
        assert lift(Ve)
        H=one(lift(chi),s)
        assert len(H)==4 and H[-1] and f.ev([o*x for x in H],e)
        assert len(univ_gcd(H,one(lift(Vs),s)))==1
        J=[K.zero]+[K.convert(inv0(i+1))*v for i,v in enumerate(H)]
        assert len(univ_gcd(H,J))==1
        extra=e-o*(H[-1]/A[-1])
        assert not f.ev([o*x for x in A],extra) and f.ev([o*x for x in H],extra)
        for x,y in ((r,s),(s,r)):
            assert len(univ_gcd(H,one(F[0].compose(x,extra),y)))==1
            U=H
            for V in F[1:]:
                U=univ_gcd(U,one(V.compose(x,extra),y))
            assert len(U)==1
        return
    M,idx=support_one_outside_terminal_pair_rows(f,r,s,A,F[:1])
    if tag in ("ell","b"):
        M2,idx2=support_one_outside_terminal_pair_rows(f,r,s,A,F[1:])
        assert idx==idx2 and len(idx)==6 and rank(K,M)==rank(K,M2)==6
        return
    assert tag=="tail" and len(idx)==12 and rank(K,M)==11
    rr,ss=support_one_outside_terminal_regular_point(K,M,idx)
    def ev(U):
        return U.compose(r,o*rr).compose(s,o*ss).get((0,0),K.zero)
    assert not ev(F[0]) and not f.ev([o*v for v in A],o*rr) and not f.ev([o*v for v in A],o*ss)
    support_one_outside_terminal_actual_cuts(K,rr,ss,ee,ev(lift(Nr)),ev(lift(a)))


def support_one_outside_terminal_all_slots():
    fields=support_one_outside_terminal_forms()
    _,A,B,rows,R,b,c,chi,Vs,Ve,Nr,a=fields
    norms=support_one_outside_terminal_norms(A,B,rows)
    B0,C0,L=map(old_projection,(b,c,R[-1]))
    assert (B0.degree(),C0.degree(),L.degree())==(6,6,2)
    U=B0*C0*L
    assert U.gcd(U.diff()).degree()==0
    assert (B0*C0).gcd(old_projection(R[0])).degree()==0
    assert C0.gcd(old_projection(Ve)).degree()==0
    assert norms[1].gcd(norms[2]).monic()==(B0**6*C0**6*L**44).monic()
    tail=norms[0].exquo(B0**3*C0**6*L**28)
    assert tail.degree()==54 and tail.gcd(U).degree()==0
    receipts=[]
    for tag,Z in (("ell",L),("b",B0),("c",C0),("tail",tail)):
        degrees=[]
        for T,k in Z.factor_list()[1]:
            assert k==1 and T.is_irreducible
            K=Ext(T.monic())
            support_one_outside_terminal_fibre(K,fields,tag)
            degrees.append(T.degree())
        receipts.append(degrees)
    assert receipts==[[2],[1,2,3],[1,1,1,1,2],[23,31]]
    print("Paid first-old kernel, outside terminal and distinguished penultimate:",
          "164 with exact b^3 c^6 ell^28 deflation and residual fields 23/31;",
          "274/274, gcd160=b^6 c^6 ell^44; four rank6 and five conductor restores;",
          "two common-w gcd0 and two literal-one exclusions.",flush=True)


if __name__=="__main__":
    assert tuple(argv[1:]) in ((),("--both-distinguished",),("--one-outside",),("--ratio-free-both",),
                               ("--ratio-free-one-outside-fourth",),("--support-one-terminal-one",),
                               ("--support-one-penultimate-one",),("--support-one-fourth-both-distinguished",),
                               ("--ratio-free-both-all-slots",),("--support-one-both-endpoints-outside",),("--support-one-distinguished-terminal-all-slots",),("--support-one-outside-terminal-all-slots",))
    if "--support-one-outside-terminal-all-slots" in argv:
        support_one_outside_terminal_all_slots()
    elif "--support-one-distinguished-terminal-all-slots" in argv:
        support_one_distinguished_terminal_all_slots()
    elif "--support-one-both-endpoints-outside" in argv:
        support_one_both_endpoints_outside()
    elif "--ratio-free-both-all-slots" in argv:
        ratio_free_both_all_slots()
    elif "--support-one-fourth-both-distinguished" in argv:
        support_one_fourth_both_distinguished()
    elif "--support-one-penultimate-one" in argv:
        support_one_penultimate_one()
    elif "--support-one-terminal-one" in argv:
        support_one_terminal_one()
    elif "--ratio-free-both" in argv:
        both_distinguished_ratio_free()
    elif "--ratio-free-one-outside-fourth" in argv:
        one_outside(ratio_free_fourth=True)
    else:
        if "--one-outside" not in argv:
            both_distinguished()
        if "--both-distinguished" not in argv:
            one_outside()
