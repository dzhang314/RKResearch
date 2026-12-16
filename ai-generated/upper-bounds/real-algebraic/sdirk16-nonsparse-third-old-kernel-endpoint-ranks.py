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
    Wr=pmul([R.one*(-s),R.one],W)
    Ws=pmul([R.one*(-r),R.one],W)
    def jmom(j,x,P,W):
        return M([R.zero]*j+W)-ve(W,x)*(x**j/P)
    Nr=[jmom(j,r,dr,Wr)for j in range(3)]
    Ns=[jmom(j,s,ds,Ws)for j in range(3)] if e is None else [
        M([R.zero]*j+Ws)-w2*s**j for j in range(3)]
    ir=(r-s).inverse();iss=-ir
    u1=Nr[1]*ir+Ns[1]*iss
    v1=Nr[0]*ir+Ns[0]*iss
    ux=Nr[1]*(r*ir)+Ns[1]*(s*iss)
    vx=Nr[0]*(r*ir)+Ns[0]*(s*iss)
    def mu(H):
        return [(H[j-1]*inv0(j)if j else R.zero)-(H[j]if j<len(H)else R.zero)
                for j in range(len(H)+1)]
    def Xi(H0,Am=A,Mr=Nr[0],Ms=Ns[0]):
        H=H0[:];quo=[R.zero]*3
        for k in range(len(H)-1,1,-1):
            t=H[k];quo[k-2]=t
            H[k-1]=H[k-1]-t*Q[1];H[k-2]=H[k-2]-t*Q[0]
        return sum((a*q for a,q in zip(Am,quo)),R.zero)+ve(H0,r)*Mr*ir+ve(H0,s)*Ms*iss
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
            Aw=[M([R.zero]*j+pmul(Q,WW))for j in range(3)]
            Mr=jmom(0,r,dr,pmul([R.one*(-s),R.one],WW))
            Ms=jmom(0,s,ds,pmul([R.one*(-r),R.one],WW))
            fw,gw,cw,Cw=[Xi(mu(B),Aw,Mr,Ms)for B in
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
        Aw=[M([R.zero]*j+pmul(Q,WW))for j in range(3)]
        Mr=jmom(0,r,dr,pmul([R.one*(-s),R.one],WW))
        Ms=M(pmul([R.one*(-r),R.one],WW))-(V*s-Z)*w2
        B=([R.one],[R.zero,R.one],Q,[R.zero]+Q)
        fw,gw,cw,Cw=[Xi(mu(H),Aw,Mr,Ms)for H in B]
        Vw,Zw=cw*A1-Cw*A0,cw*A2-Cw*A1
        U,Wrow=[u1,ux,A1,A2],[v1,vx,A0,A1]
        raw=[Xi(H,Aw,Mr,Ms)for H in B]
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
    R0,R1,R2=(A*gr-B*gs for A,B in zip(Nr,Ns))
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


if __name__=="__main__":
    assert tuple(argv[1:]) in ((),("--both-distinguished",),("--one-outside",),("--ratio-free-both",),
                               ("--ratio-free-one-outside-fourth",),("--support-one-terminal-one",))
    if "--support-one-terminal-one" in argv:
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
