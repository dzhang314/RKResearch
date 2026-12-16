#!/usr/bin/env python3
"""Anchored weak-mean one-missing third-old proof: exact interval components."""
from pathlib import Path
from runpy import run_path

base=Path(__file__).resolve().parent
fixed=run_path(str(base/"sdirk16-weak-mean-one-missing-old-second.py"))
P=fixed["P"]
for key in ("Ball","zero","one","hull","prod","peval","M","RT","model","interp","roots","cover","sep","mucheck","det"):
    globals()[key]=P[key]


def lower(H):
    sep(H)
    return min(abs(H.lo),abs(H.hi))


def pow2(e):
    return 1 << (Ball.bits+e)


def scalar_extra(points):
    for i,x in enumerate(points):
        for u in points[:i]:
            sep(x-u)
    H=hull(points)
    v=M([zero]+H)/sep(M(H))
    for u in points:
        sep(u-v)
    return v


def old_a(c,y,ky):
    u=mucheck(y,hull([c]))+ky*c*c/2
    v=mucheck(y,hull([c,one]))-ky*c*c*(3-c)/6
    return ((2-3*c)*v-c*u)/sep((one-c)*v-u)


def known_cut(c,z,y,a,t,missing,ky,kz):
    # All y=0 or c=0 charts here have these five distinct known clocks.
    v=scalar_extra([y,z,c,one,a])
    labels=[y,z,c,one,a,v]
    if not missing:
        return min(lower(t-u)for u in labels)
    dy,dz,dc=[M(hull(labels[:i]+labels[i+1:]))for i in range(3)]
    pi_c=ky*dy+(c-y)*(kz*dz-ky*dy)/sep(z-y)
    return lower((dc-pi_c)*peval(RT(c),c)-prod(c-u for i,u in enumerate(labels)if i!=2))


def add(*X):
    A=[zero]*max(map(len,X))
    for U in X:
        for i,u in enumerate(U):
            A[i]+=u
    return A


def mul(A,B):
    C=[zero]*(len(A)+len(B)-1)
    for i,a in enumerate(A):
        for j,b in enumerate(B):
            C[i+j]+=a*b
    return C


def power(A,n):
    B=[one]
    for j in range(n):
        B=mul(B,A)
    return B


def scale(A,k):
    return [x*k for x in A]


def hom(P,Y,L):
    d=len(P)-1
    return add(*(scale(mul(power(Y,i),power(L,d-i)),v)for i,v in enumerate(P)))


def homval(P,Y,L):
    return sum(v*Y**i*L**(len(P)-1-i)for i,v in enumerate(P))


def missing_zero():
    X,Y,L=[zero,one],hull([zero,4*one]),hull([2*one])
    E3,E4,E6=[hull([j*one])for j in (3,4,6)]
    ts=roots([R[0]for R in model])
    assert len(ts)==2
    sep(ts[0]-ts[1])
    cuts=([],[])
    for t in (zero,*ts):
        missing=t is zero
        R=RT(t)
        if missing:
            F=add(mul(mul(E6,E3),hom(R,Y,L)),
                  scale(mul(mul(mul(X,power(E4,3)),L),mul(E3,R)),-1),
                  scale(mul(mul(X,L),E6),4*R[0]))
            assert len(F)==11 and F[-1].contains0()
        else:
            H=R[1:]
            F=add(mul(E6,hom(H,Y,L)),scale(mul(mul(X,power(E4,2)),mul(L,H)),-1))
            assert len(F)==8 and F[-1].contains0()
        F=F[:-1]
        for z in cover(F,85):
            for j in (0,2,3,4):
                sep(z-j)
            y=z*(z-4)/(z-2)
            a=(2*z**4-25*z**3+92*z*z-96*z+24)/sep((z*z-8*z+4)*(z*z-6*z+6))
            ky=-2*z/((z-3)*(z-2)**2)
            kz=-2*(z-6)/((z-4)**2*(z-3))
            cuts[missing].append(known_cut(zero,z,y,a,t,missing,ky,kz))
    assert [len(A)for A in cuts]==[4,5]
    assert min(cuts[1])>pow2(4)
    return cuts


def first_zero():
    def val(z,missing):
        Y=z*(z-4)
        L=z-2
        if missing:
            R=[a*L*L+b*L*Y+d*Y*Y for a,b,d in zip(*model)]
            return L*(z*(z-4)**3*(z-3)*peval(R,z)-4*z*(z-6)*R[0])-(z-6)*(z-3)*homval(R,Y,L)
        q=[homval(R,Y,L)for R in model]
        g=[4*(z-6)*R[0]-(z-4)**3*(z-3)*peval(R,z)for R in model]
        # The exact quadratic Sylvester determinant is division-free.
        H=det([q+[zero],[zero]+q,g+[zero],[zero]+g])
        return H/(z*z*(z-4)**2)
    cuts=([],[])
    for missing,cap in ((True,13),(False,24)):
        ns=[one*j/2 for j in range(-20,25)if j not in (0,8)][:cap+1]
        F=interp(lambda z:val(z,missing),ns)
        zs=cover(F,75)
        assert len(zs)==(7 if missing else 10)
        for z in zs:
            for j in (0,2,3,4):
                sep(z-j)
            L=z-2
            Y=z*(z-4)
            c=Y/L
            ky=-(z-3)*(z-2)**2/(2*z)
            kz=(z-6)*(z-2)**2/(z*(z-4)**2)
            an=(z-2)*(3*z**5-47*z**4+268*z**3-650*z*z+588*z-168)
            ad=(z*z-6*z+6)*(z**4-13*z**3+58*z*z-96*z+56)
            a=an/sep(ad)
            tr=[homval(R,Y,L)for R in model]
            for t in ([c]if missing else roots(tr)):
                if not missing:
                    R=RT(t)
                    H=4*(z-6)*R[0]-(z-4)**3*(z-3)*peval(R,z)
                    if not H.contains0():
                        continue
                cuts[missing].append(known_cut(c,zero,z,a,t,missing,ky,kz))
    assert [len(A)for A in cuts]==[10,7]
    return cuts


def early_difference(y,z,c,ky,kz,labels,places):
    ds=[sep(M(hull(labels[:i]+labels[i+1:])))for i in range(len(labels))]
    K=hull([y,z,c])
    ans=[]
    for i in places:
        u=labels[i]
        ku=(ky*ds[0]+(u-y)*(kz*ds[1]-ky*ds[0])/(z-y))/ds[i]
        H=(y-c)*ky*mucheck(u,K)-(u-c)*ku*mucheck(y,K)+ky*ku*(u-y)*mucheck(c,K)
        ans.append(lower(H))
    return ans


def missing_third():
    from contextlib import redirect_stdout
    from io import StringIO
    with redirect_stdout(StringIO()):
        Q=run_path(str(base/"sdirk16-weak-mean-nonproportional.py"))
    cuts=[]
    for (l,h),k in Q["iv"]:
        assert k==1
        ball=Q["from_rational"]
        rr=Ball(ball(l).lo,ball(h).hi)
        cc=-Q["enclose_poly"](Q["e"],rr)/sep(Q["enclose_poly"](Q["d"],rr))
        assert cc.hi<0
        y,z=rr*cc,Q["enclose_fn"](Q["Z"],rr,cc)*cc
        ky,kz=[Q["enclose_fn"](Q[n],rr,cc)for n in ("ky","kz")]
        a=old_a(cc,y,ky)
        pts=[y,z,cc,one,a]
        v=scalar_extra(pts)
        cuts+=early_difference(y,z,cc,ky,kz,pts+[v],(3,4,5))
    assert len(cuts)==12 and min(cuts)>pow2(-3)
    return cuts


def terminal_one():
    # Reuse the identical padded root projector with a different physical
    # completion callback and a balanced c/y interval depth.
    def complete(c,y,z,t,R,missing,ky,kz):
        assert not missing
        a=old_a(c,y,ky)
        pts=[y,z,c,a,one]
        v=scalar_extra(pts)
        return early_difference(y,z,c,ky,kz,pts+[v],(3,5))
    R=RT(one)
    cs=cover(R,145)
    assert len(cs)==4
    counts=[[],[],[]]
    for c in cs:
        sep(c)
        sep(c-one)
        bank=[(one,R,False)]
        a,b=fixed["degenerate"](c,bank)
        x,y,(p,q)=fixed["regular"](c,bank,completion=complete,depth=75)
        assert (x,y,len(q))==(8,8,0)
        for C,D in zip(counts,(a,b,p)):
            C+=D
    assert [len(A)for A in counts]==[8,12,64]
    return counts


def first_one_zero_response():
    zs=cover([-24*one,36*one,-12*one,one],85)
    assert len(zs)==3
    out=[]
    for z in zs:
        c=(z*z-6*z+4)/sep(z-4)
        ts=roots([peval(r,c)for r in model])
        assert len(ts)==2
        sep(ts[0]-ts[1])
        for t in (c,*ts):
            out.append(lower(peval(RT(t),z)))
    assert len(out)==9
    return out


def first_one_regular():
    # Old modular candidate cover on the pure terminal projection.
    import sympy as sp
    from sympy.polys.domains import GF
    from sympy.polys.rings import ring
    from sympy.polys.agca.extensions import MonogenicFiniteExtension as Ext
    H=run_path(str(base/"sdirk16-nonsparse-third-old-kernel-endpoint-ranks.py"))
    p=H["p"]
    Y,C,Z=P["y"],P["c"],P["z"]
    coeff=P["r"]
    P0=P["P5"].as_expr().subs(Y,1)
    Fm=P["Fm"].as_expr().subs(Y,1)
    Fn=P["An"].as_expr().subs(Y,1)
    Pn0,Pn1=[P[k].subs(Y,1)for k in ("p0","p1")]
    assert sp.degree(Pn0,C)==2
    B=Z*Z-4*Z+1
    assert sp.expand(sp.Poly(P0,C).nth(3)-B*(B+5))==0
    assert sp.expand(sp.Poly(Fm,C).nth(4)-4*coeff[4]*B)==0
    # The c=0 multiplicity of the missing-terminal norm is before model specialization.
    M=Fm.subs(C,0)
    assert sp.expand(M-coeff[0]*(Z*Z-5*Z+2))==0
    Q0,S0=sp.div(P0.subs(C,0),M,Z)
    Q1,S1=sp.div(sp.diff(P0,C).subs(C,0)-Q0*sp.diff(Fm,C).subs(C,0),M,Z)
    assert sp.cancel(S0)==sp.cancel(S1)==0
    X,z,t,c=ring("z,T,c",GF(p))
    f=H["ResidueRows"](X)
    RT=f.rt(t)
    assert H["RB"][2][4] and H["RB"][0][0]
    def synth(R,c):
        out=R[1:]
        for i in (2,1,0):
            out[i]=R[i+1]+c*out[i+1]
        return out+[X.zero]
    def expand(F,cf):
        return sum((X.one*(int(v.p)*pow(int(v.q),-1,p)%p)*z**i*c**j
                    *prod(v**n for v,n in zip(cf,qq)if n)for (i,j,*qq),v in sp.Poly(F,Z,C,*coeff).terms()),X.zero)
    Pz=expand(P0,[X.one]*5)
    Pa,Pb=[expand(F,[X.one]*5)for F in (Pn0,Pn1)]
    rows=[]
    for missing,F,cf in ((True,Fm,f.rt(c)),(False,Fn,synth(RT,c))):
        G=expand(F,cf)
        Inn=Pz.resultant(G)
        if not missing:
            A=f.ev(RT,c).drop(z)
            Inn=A.resultant(Inn)
        T=sp.Poly.from_dict({(m[-1],):int(v)for m,v in Inn.items()},C,modulus=p)
        assert (T.degree(),int(T.LC())%p)==((34,361)if missing else (62,143))
        factor=sp.Poly((C-1)**(8 if missing else 16)*(C**4 if missing else 1),C,modulus=p)
        tail=T.exquo(factor)
        rows.append((missing,G,tail))
    counts=[]
    for missing,G,tail in rows:
        degrees=[]
        for A0,k in tail.factor_list()[1]:
            assert k==1 and A0.is_irreducible
            degrees.append(A0.degree())
            K=Ext(A0.monic());cc=K.generator
            Q,x,t=ring("z,T",K)
            f=H["ResidueRows"](Q)
            zp,o=Q.zero,Q.one
            c=o*cc
            def at(P):
                V={}
                for (i,j,k),v in P.items():V[i,j]=V.get((i,j),K.zero)+K.convert(int(v))*cc**k
                return Q.from_dict({m:a for m,a in V.items()if a})
            def one(P):
                return [P.get((i,0),K.zero)for i in range(P.degree(x)+1)]if P else []
            Pz0,Fz=at(Pz),at(G)
            assert Pz0.degree(x)==5 and Fz.degree(x)==2
            if missing:
                S=H["univ_gcd"](one(Pz0),one(Fz))
                assert len(S)==2
                zz,tt=-S[0],cc
            else:
                Rt=f.ev(f.rt(t),c)
                assert Rt.degree(t)==2
                Pz0=Pz0*Pz0.LC.inverse()
                Rt=Rt*Rt.LC.inverse()
                idx=[(i,j)for i in range(5)for j in range(2)]
                mat=[]
                for k in idx:
                    W=Fz.mul_monom(k).rem(Pz0).rem(Rt)
                    mat.append([W.get(i,K.zero)for i in idx])
                assert H["rank"](K,mat)==9
                N=[r+[K.zero]for r in mat]+[[K.one]+[K.zero]*9+[K.one]]
                for i in range(10):
                    k=next(k for k in range(i,len(N))if N[k][i])
                    N[i],N[k]=N[k],N[i]
                    v=N[i][i].inverse()
                    N[i]=[a*v for a in N[i]]
                    for j in range(len(N)):
                        if j!=i and N[j][i]:
                            v=N[j][i]
                            N[j]=[a-v*b for a,b in zip(N[j],N[i])]
                assert all(not r[-1]for r in N[10:])
                zz,tt=N[idx.index((1,0))][-1],N[idx.index((0,1))][-1]
            z,t=o*zz,o*tt
            assert (z-c)*(z-o)*(c-o)*c
            assert not Pz0.compose(Q.gens[0],z).compose(Q.gens[1],t)
            assert not Fz.compose(Q.gens[0],z).compose(Q.gens[1],t)
            if not missing:
                assert not f.ev(f.rt(t),c)
            def inv(U):
                assert U and U.degree()==0
                return U.LC.inverse()
            a0,b0=[at(V).compose(x,z)for V in (Pa,Pb)]
            ky=-b0*inv(c*c*a0)
            kz=-b0*inv(c*c*(o-c)**2)
            assert ky*kz
            U=(-o+ky*c*c)*pow(2,-1,p)
            V=(3*c-o-ky*c*c*(3-c))*pow(6,-1,p)
            a=((2-3*c)*V-c*U)*inv((o-c)*V-U)
            assert (a-o)*(a-c)*(a-z)*(a-t)
            K0=f.hull(c,o,z)
            mu_y,mu_c=[f.ev(f.mu(K0),u)for u in (o,c)]
            R=f.rt(t)
            def third(u,d,dy,dz):
                pi=ky*dy+(u-o)*(kz*dz-ky*dy)*inv(z-o)
                return (o-c)*ky*f.ev(f.mu(K0),u)*d-(u-c)*pi*mu_y+ky*pi*(u-o)*mu_c
            if missing:
                fixed=[o,z,a,c]
                S=f.hull(*fixed)
                def row(B):
                    d=[f.M(f.mul(f.hull(*(fixed[:k]+fixed[k+1:])),B))for k in (0,1,3)]
                    pi=ky*d[0]+(c-o)*(kz*d[1]-ky*d[0])*inv(z-o)
                    return f.M(f.mul(S,B)),(d[2]-pi)*f.ev(R,c)-prod(c-v for v in fixed[:3])*f.ev(B,c)
                A1,A2,A3=[row([zp]*k+[o])for k in range(3)]
                i0=inv(A1[0]*A2[1]-A1[1]*A2[0])
                q0=(A2[0]*A3[1]-A2[1]*A3[0])*i0
                q1=(A1[1]*A3[0]-A1[0]*A3[1])*i0
                Q2=[q0,q1,o]
                dy,dz,da=[f.M(f.mul(f.hull(*(fixed[:i]+fixed[i+1:])),Q2))for i in range(3)]
                assert third(a,da,dy,dz)
                V=f.M(f.mul(S,[x+q1,o]))
                assert len(H["univ_gcd"](one(x*x+q1*x+q0),one(third(x,V,dy,dz))))==1
            else:
                known=[o,z,c,a,t]
                S=f.hull(*known)
                u=f.M([zp]+S)*inv(f.M(S))
                sites=[o,z,c,a,u,t]
                d=[f.M(f.hull(*(sites[:i]+sites[i+1:])))for i in range(6)]
                assert all(third(sites[i],d[i],d[0],d[1])for i in (3,4))
        counts.append(degrees)
    assert counts==[[2,7,13],[1,1,4,7,33]]
    print("Literal first one: old degrees 34/62; residual fields",counts,
          "with strict third cuts on all finite candidate roots.",flush=True)



def second_zero_response():
    # Q at the actual second clock; both old c and first live y are roots.
    def Q(z):
        return [z*z*(z-6),-6*z*(z-5),6*(z-4)]
    def values(z):
        return [peval(R,z)for R in model]
    def norm(A,B):
        m,n=len(A)-1,len(B)-1
        rows=[([zero]*j+C+[zero]*(nbr-1-j))for C,nbr in ((A,n),(B,m))
              for j in range(nbr)]
        return det(rows)
    def proj(z,missing):
        C,B,A=Q(z)
        R=values(z)
        if missing:
            return norm([C,B,A],R)
        # Cubic (R_T(X)-R_T(z))/(X-z), with quadratic T-coefficients.
        d=[ [sum(R[j]*z**(j-k-1)for j in range(k+1,5))for R in model]
            for k in range(4)]
        u=add(scale(d[0],A*A),scale(d[2],-A*C),scale(d[3],B*C))
        v=add(scale(d[1],A*A),scale(d[2],-A*B),scale(d[3],B*B-A*C))
        H=scale(add(scale(mul(u,u),A),scale(mul(u,v),-B),scale(mul(v,v),C)),one/(A*A))
        return norm(R,H)
    # Bounded roots in T at z-infinity for the second projection.
    sep(model[2][4])
    for missing,n,floor in ((True,14,-3),(False,30,-6)):
        points=[one*j/2 for j in range(-n-2,n+3)if j!=8][:n+1]
        P=interp(lambda z:proj(z,missing),points)
        boxes=cover(P,88)
        assert len(boxes)==14
        cuts=[]
        for z in boxes:
            sep(z)
            sep(z-4)
            sep(peval([j*P[j]for j in range(1,n+1)],z))
            cs=roots(Q(z))
            assert len(cs)==2
            sep(cs[0]-cs[1])
            ts=[None]if missing else roots(values(z))
            if not missing:
                assert len(ts)==2
                sep(ts[1]-ts[0])
            for c,y in (cs,cs[::-1]):
                for t in ts:
                    T=c if missing else t
                    if not peval(RT(T),z if missing else c).contains0():
                        continue
                    for e in (c,y,z,T,c-one,y-one,z-one,T-one,c-y,z-y,z-c):
                        sep(e)
                    if not missing:
                        sep(T-c)
                    k=-(y*(z-1)-(z*z/2-z))/sep(z*z/2-z-c*(z-1))
                    sep(k)
                    a=old_a(c,y,k)
                    cuts.append(known_cut(c,z,y,a,T,missing,k,zero))
        assert len(cuts)==14 and min(cuts)>pow2(floor)
        print("Zero second response:", "T=c" if missing else "T!=c",
              "degree/boxes/cuts", n,len(boxes),len(cuts),"floor",floor,flush=True)



def third_constant_zero():
    # Actual B=0 forces P=X/c, z=3, y=-c-3, and w in {2,4}.
    def E(c):
        return [R[0]-3*c*(c+3)*R[3]for R in model]
    def F(c):
        return [R[1]+c*R[2]+(c*c+3*c+9)*R[3]+c*c*c*R[4]for R in model]
    def norm(c):
        e,f=E(c),F(c)
        return det([e+[zero],[zero]+e,f+[zero],[zero]+f])
    for missing,n,floor in ((True,4,2),(False,10,1)):
        G=interp((lambda c:peval(E(c),c))if missing else norm,
                 [one*j/2 for j in range(-n//2,n//2+1)])
        cs=cover(G,90)
        assert len(cs)==n
        cuts=[]
        for c in cs:
            y,z=-c-3,3*one
            for h in (c,c-one,y,y-one,c*c-4*c+2):
                sep(h)
            sep(peval([j*G[j]for j in range(1,n+1)],c))
            ts=[c]if missing else roots(E(c))
            if not missing:
                assert len(ts)==2
                sep(ts[1]-ts[0])
            for t in ts:
                if not missing and not peval(F(c),t).contains0():
                    continue
                if not missing:
                    sep(t-c)
                sep(t-one)
                a=old_a(c,y,y/c)
                for w in (2*one,4*one):
                    nodes=[y,z,w,c,one,a]
                    for j,x in enumerate(nodes):
                        for v in nodes[:j]:
                            sep(x-v)
                    cuts.append(lower(M(hull(nodes))))
        assert len(cuts)==2*n and min(cuts)>pow2(floor)
        print("Zero paid third constant:", "T=c" if missing else "T!=c",
              "degree/boxes/cuts",n,len(cs),len(cuts),"floor",floor,flush=True)


if __name__=="__main__":
    assert __debug__
    from sys import argv
    if argv[1:]==["--zero-second-response"]:
        second_zero_response()
        raise SystemExit
    if argv[1:]==["--zero-third-constant"]:
        third_constant_zero()
        raise SystemExit
    cuts=[missing_third(),*missing_zero(),*first_zero(),*terminal_one(),first_one_zero_response()]
    first_one_regular()
    counts=[len(A)for A in cuts]
    floors=[-3,-4,4,-7,6,9,0,-22,0]
    assert counts==[12,4,5,10,7,8,12,64,9]
    assert all(min(A)>pow2(k)for A,k in zip(cuts,floors))
    print("Exactly one missing old defect at b, anchored cases:",counts,floors,flush=True)
