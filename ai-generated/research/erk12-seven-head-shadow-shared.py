"""Shared off-shadow exact replay; pass the pinned shared ERK runner as argv[1]."""
import hashlib
from pathlib import Path
import sys

def off_shadow_cross(B4,S7,G4,P3,Pinv,a,z,C,add,mul,neg,invert):
    """Cross off the unknown head coefficient; coefficient ring may be a tower quotient."""
    zero,one=C(0),C(1)

    def trim(u):
        while u and not u[-1]:
            u.pop()
        return u

    def plus(f,g):
        return trim([add(f[i] if i<len(f) else zero,g[i] if i<len(g) else zero)
                     for i in range(max(len(f),len(g)))])

    def sc(k,f):
        return trim([mul(k,v) for v in f])

    def times(f,g):
        if not f or not g:return []
        u=[zero]*(len(f)+len(g)-1)
        for i,v in enumerate(f):
            for j,w in enumerate(g):u[i+j]=add(u[i+j],mul(v,w))
        return trim(u)

    def div(f,g):
        assert g and g[-1]==one
        f=f[:];q=[]
        while len(f)>=len(g):
            u=[zero]*(len(f)-len(g))+[f[-1]]
            q=plus(q,u);f=plus(f,sc(C(-1),times(u,g)))
        return q,f

    def val(f,v):
        q=zero
        for w in f[::-1]:q=add(mul(q,v),w)
        return q

    def hom3(f,n,d):
        q=[]
        for i,v in enumerate(f):
            u=[v]
            for _ in range(i):u=times(u,n)
            for _ in range(3-i):u=times(u,d)
            q=plus(q,u)
        return q

    UU=sc(C(-1),div(times(S7,Pinv),G4)[1])
    F,rr=div(plus(S7,times(P3,UU)),G4)
    assert not rr and len(F)<=4 and len(UU)<=4
    Q3,rr=div(B4,[neg(a),one])
    assert not rr and len(Q3)==4
    Q3=sc(invert(Q3[-1]),Q3)
    inv_z=invert(C(z))
    af=mul(add(one,neg(a)),inv_z)
    fa,ua=val(F,af),val(UU,af)
    zunit=add(mul(fa,val(UU,inv_z)),neg(mul(ua,val(F,inv_z))))
    half=mul(a,invert(C(2)))
    special=val(Q3,half)
    # Pick the omitted living checkpoint x. Other two roots give u,t by Vieta.
    ps=[neg(Q3[2]),C(-1)]
    pp=plus([Q3[1]],sc(C(-1),[zero]+ps))
    de=plus(plus(sc(C(2),pp),[mul(a,a)]),sc(neg(a),ps))
    nn=plus(de,sc(neg(a),pp));dd=sc(C(z),de)
    test=plus(sc(fa,hom3(UU,nn,dd)),sc(neg(ua),hom3(F,nn,dd)))
    cols=[div([zero]*j+test,Q3)[1] for j in range(3)]
    cols=[u+[zero]*(3-len(u)) for u in cols]
    ret=zero
    for i,j,k in ((0,1,2),(1,2,0),(2,0,1)):
        ret=add(ret,mul(cols[0][i],mul(cols[1][j],cols[2][k])))
        ret=add(ret,neg(mul(cols[0][i],mul(cols[1][k],cols[2][j]))))
    return zunit,special,ret

def run(source, start, end, expected, appendix):
    i=source.index(start)
    j=source.index(end,i)
    prefix=source[i:j]
    assert hashlib.sha256(prefix.encode()).hexdigest()==expected
    exec(prefix+appendix,globals())


def main():
    source=Path(sys.argv[1]).read_text()
    chosen=set(sys.argv[2:])
    if not chosen or "off_shadow_living9" in chosen:
        run(source, "def proper_nonlocal_lobatto_mixed(", "    def check(p,z,delta):",
            "578283ae9f8f1e8bc92008a5202e914f02cc7d1d81123ef45c011751ddd98856", "    def try_shadow(p,z,delta):\n        rev,H6,Hb,d=reverse_frame(p,z)\n        iv=lambda u:pow(int(u)%p,-1,p)\n        h=iv(2); x,y=(1-delta)*h%p,(1+delta)*h%p\n        out=[]\n        for fac,mult in S.factor_list(rev)[1]:\n            assert mult==1 and fac.is_irreducible\n            K=FiniteExtension(fac.monic()); assert K.is_Field\n            l=K.generator\n            A,a,Va,Vb,Vc,H=moments(p,z,K,l)\n            Yy,Y=ring('Y',A)\n            ccK=lambda x:K.convert(int(x)%p)\n            ret=lambda q:sum((ccK(k0)*l**i[0] for i,k0 in q.terms()),K.zero)\n            assert H.degree()==3\n            Ddc=Vb[0]*Vc[1]-Vb[1]*Vc[0]\n            assert egcd(A,a,H,Ddc).degree()==0\n            bb=Va[0]*Vc[1]-Va[1]*Vc[0]\n            cc=Vb[0]*Va[1]-Vb[1]*Va[0]\n            Ds=D(Y).exquo(Y-(1-z)%p)\n            Ma=Y**2*(6*Y**2-15*a*Y+10*a*a)*iv(120)\n            B4=4*Yy(Ddc*Ds(a))*Ma-4*Yy(Ddc*Ma(a))*Ds-Yy(Ds(a))*Y*(Y-a)*(Yy(bb)*Y+Yy(cc))\n            def div(v,f):\n                r=A(v);q=A.zero\n                while r and r.degree()>=f.degree():\n                    t=A(r.LC/f.LC)*a**(r.degree()-f.degree())\n                    r-=t*f;q+=t\n                return q,r\n            def red(v):return div(v,H)[1]\n            def inva(f):\n                f=red(f)\n                q0,q1,s0,s1=H,f,A.zero,A.one\n                while q1:\n                    q,r=div(q0,q1)\n                    q0,q1,s0,s1=q1,r,s1,s0-q*s1\n                return red(A(q0.LC.inverse())*s0) if q0.degree()==0 else None\n            Xs,Xv=ring('Xv',A)\n            S7=Xv*(Xv-h)*(Xv-Xs(A(l)))*sum((Xs(v)*(1-z*Xv)**i[0] for i,v in B4.items()),Xs.zero)\n            wx,wy,wd,wl=ccK(x),ccK(-y),ccK(10*iv(delta)*d*d*(d-1)*(d-h)),ret(H6)*(ccK(10)*ret(Hb)/ccK(delta)).inverse()\n            pts=[ccK(x),ccK(y),ccK(d),l];ws=[wx,wy,wd,wl]\n            assert all(ws) and len(set(map(str,pts)))==4\n            G4=prod(Xv-Xs(A(v)) for v in pts)\n            P3,Pinv=Xs.zero,Xs.zero\n            for j,r in enumerate(pts):\n                f=prod(Xv-Xs(A(t)) for i,t in enumerate(pts) if i!=j)*Xs(A(prod(r-t for i,t in enumerate(pts) if i!=j).inverse()))\n                P3+=f*Xs(A(ws[j]));Pinv+=f*Xs(A(ws[j].inverse()))\n            pack=lambda f:[red(f.get((i,),A.zero)) for i in range(f.degree()+1)]\n            def checked_inv(v):\n                u=inva(v)\n                assert u is not None\n                return u\n            eqs=off_shadow_cross(pack(B4),pack(S7),pack(G4),pack(P3),pack(Pinv),\n                                 a,z,A,lambda u,v:red(u+v),lambda u,v:red(u*v),lambda v:-v,checked_inv)\n            got=tuple(egcd(A,a,H,v).degree() for v in eqs)\n            assert got==(0,0,0)\n            out.append((fac.degree(),)+got)\n        return out\n\n    p=181\n    zs=[u for u in range(p) if D(u)%p==0]\n    ds=[u for u in range(p) if 5*u*u%p==1]\n    assert zs==[52,81,91,101,130] and ds==[67,114]\n    sizes=[[1,2],[1,2],[1,1,1],[1,2],[1,2]]\n    for z,sz in zip(zs,sizes):\n        for delta in ds:\n            got=sorted(try_shadow(p,z,delta))\n            assert got==[(j,0,0,0) for j in sz]\n    print(\"shadow living9 reverse equal: p181 22 factor fields, three gcds one\")\nproper_nonlocal_lobatto_mixed()\n")
    if not chosen or "off_shadow_same10" in chosen:
        run(source, "def proper_nonlocal_lobatto_equal_live10(", "            early=xpmul",
            "d3efa1135f79387b8ed1a8b306a8731312df009d78a16cdcf080093d65e9a846", "            assert ideal_rank([Delta])==9\n            C=lambda u:aconst(T(u))\n            S7=xpmul(xpmul(xv,xpmul([[-d],one],[[-x],one])),xpval(hull,Y))\n            wh=x*x*(x-1)*(x-T(inv(2)))\n            G3=QB*(x-d)\n            qinv=inv_mod(G3,Q)\n            p_inv=inv_mod(wh,G3)\n            assert qinv is not None and p_inv is not None\n            wl=red(H6*inv_mod(f_s*(x-1)*(x-d),Q))\n            w_inv=inv_mod(wl,Q)\n            assert w_inv is not None\n            g3=[C(G3.get((i,),T.zero)) for i in range(4)]\n            P4=xpadd([C(wh.get((i,),T.zero)) for i in range(5)],\n                     xpsc(C(red((wl-wh)*qinv)),g3))\n            Pinv=xpadd([C(p_inv.get((i,),T.zero)) for i in range(3)],\n                       xpsc(C(red((w_inv-p_inv)*qinv)),g3))\n            G4=xpsc(C(inv(5)),xpmul(g3,[[-x],one]))\n            P3=P4[:]\n            if len(P3)==5:P3=xpsub(P3,xpsc(P3[-1],G4))\n            def flatten(v):\n                return [v[a].get((j,),K.zero) if a<len(v) else K.zero for a in range(3) for j in range(3)]\n            def material(v):\n                return trim([T.from_dict({(j,):v[3*a+j] for j in range(3)}) for a in range(3)])\n            def checked_inv(v):\n                if len(v)==1 and v[0].degree()==0:return C(v[0].LC.inverse())\n                rows={}\n                for k in range(9):\n                    basis=[K.zero]*9;basis[k]=K.one\n                    cols=flatten(mula(material(basis),v))+basis\n                    for j,old in sorted(rows.items()):\n                        if cols[j]:\n                            t0=cols[j]\n                            cols=[r-t0*u for r,u in zip(cols,old)]\n                    pivot=next((j for j,u in enumerate(cols[:9]) if u),None)\n                    assert pivot is not None\n                    rows[pivot]=[u/cols[pivot] for u in cols]\n                target=[K.one]+[K.zero]*17\n                for j,old in sorted(rows.items()):\n                    if target[j]:\n                        t0=target[j]\n                        target=[u-t0*v for u,v in zip(target,old)]\n                v0=material([-u for u in target[9:]])\n                assert mula(v0,v)==one\n                return v0\n            eqs=off_shadow_cross(hull,S7,G4,P3,Pinv,a_var,z,C,adda,mula,\n                                 lambda v:sc(-T.one,v),checked_inv)\n            ranks=tuple(ideal_rank([v]) for v in eqs)\n            assert ranks==(9,9,9)\n            return Re.degree(),ranks\n        return reverse()\n\n    p=113\n    for z in (7,57):\n        P,F,DD=db(p,z)\n        assert DD.degree()==3 and DD.is_irreducible\n        K=FiniteExtension(DD.monic()); assert K.is_Field\n        got=check(p,z,K,K.generator)\n        assert got==(3,(9,9,9))\n        print(\"shadow same-clock living10 reverse equal: p113 z, cubic, three ideal ranks\",z,got)\nproper_nonlocal_lobatto_equal_live10()\n")
    if not chosen or "off_shadow_bothraw_bothlive" in chosen:
        run(source, "def proper_nonlocal_lobatto_both_raw_early(", "        S8=ypmul",
            "deeafd305cfdfff4a1532707fb76b274ef0d82ed17c12266d74a888fa55ad877", "        assert gcd(H,de).degree()==0\n        G4=(Q*K2).monic(); P3=W0.rem(G4);Pinv=W0.invert(G4)\n        S7=ypmul(coeff(P(X)*L),ypval(late,[T.one,T(-z)]))\n        red=lambda q:T(q).rem(H)\n        def checked_inv(v):\n            u,w,g=v.gcdex(H)\n            assert g==T.one\n            return red(u)\n        eqs=off_shadow_cross(list(map(red,late)),list(map(red,S7)),coeff(G4),coeff(P3),coeff(Pinv),\n                             av,z,T,lambda u,v:red(u+v),lambda u,v:red(u*v),lambda v:-v,checked_inv)\n        got=tuple(gcd(H,t).degree() for t in eqs)\n        assert got==(0,0,0)\n        print(\"shadow raw9/raw10 both-living, p113 z and three gcd degrees\",z,got)\nproper_nonlocal_lobatto_both_raw_early()\n")
    if not chosen or "weighted_same10_bothraw" in chosen:
        run(source, "def proper_nonlocal_lobatto_equal_live10(", "        def norm(q):",
            "d8024aec5706b1577f5bb3be156e8dc1ea70597284765cf8988e1c3fea56a590", "        from itertools import permutations\n        from math import prod\n        A,a=ring('a',K)\n        YR,Y=ring('Y',A)\n        def cd(f,g):\n            q=A.zero;r=f\n            while r and r.degree()>=g.degree():\n                v=A(r.LC/g.LC)*a**(r.degree()-g.degree());q+=v;r-=v*g\n            return q,r\n        def ex(f,g):\n            q,r=cd(f,g);assert not r\n            return q\n        def gcf(f,g):\n            while g:f,g=g,cd(f,g)[1]\n            return f*A(f.LC.inverse()) if f else f\n        def gy(f,g):\n            q=YR.zero;r=f\n            while r and r.degree()>=g.degree():\n                assert g.LC==A.one\n                v=YR(r.LC)*Y**(r.degree()-g.degree());q+=v;r-=v*g\n            assert not r\n            return q\n        U0,U1,U2a=[A(U2.get((i,),K.zero)) for i in range(3)]\n        W0,W1,W2a=[A(W2.get((i,),K.zero)) for i in range(3)]\n        ar=U2a*W1-U1*W2a\n        br=U2a*W0-U0*W2a\n        cr=U1*W0-U0*W1\n        # Reflect the pair sum/product equation.\n        az,bz,cz=ar,ar+z*br,ar+2*z*br+z*z*cr\n        s=A((1-z)%p);e=A(K.one-z*d.LC)\n        wt=Y*(1-Y)*(Y-s)*(Y-e)\n        M=Y**2*(6*Y**2-15*a*Y+10*a*a)*inv(120)\n        def moment(f):return sum((v*inv(j+1) for (j,),v in f.items()),A.zero)\n        IM=[moment(wt*Y**j) for j in range(8)]\n        assert any(IM[i+2]*IM[j+3]-IM[j+2]*IM[i+3] for i,j in ((0,1),(0,2),(1,2)))\n        D0=[[IM[i+j+3] for j in range(3)] for i in range(3)]\n        assert sum(((-1)**sum(perm[i]>perm[j] for i in range(3) for j in range(i+1,3))*prod(D0[k][perm[k]] for k in range(3)) for perm in permutations(range(3))),A.zero)\n        rows=[[moment(wt*Y**j*b) for b in (4*Y*M,4*M,-Y*(Y-a)**2,-Y**2*(Y-a)**2,-Y**3*(Y-a)**2)] for j in range(3)]\n        rows.append([A.zero,A.zero,az,bz,cz])\n        perms=[(i,(-1)**sum(i[k]>i[l] for k in range(4) for l in range(k+1,4))) for i in permutations(range(4))]\n        vec=[]\n        for i in range(5):\n            cols=[j for j in range(5) if j!=i]\n            vec.append((-1)**i*sum((sg*prod(rows[j][cols[perm[j]]] for j in range(4)) for perm,sg in perms),A.zero))\n        rr1,rr0,k0,k1,k2=vec\n        ra=rr0+a*rr1\n        gg=A.zero\n        for v in vec:gg=gcf(gg,v)\n        assert gg.degree()==0\n        assert rr0.degree()==6 and ra.degree()==7, [v.degree() for v in vec]\n        assert rr0.get((0,),K.zero) and gcf(rr0,ra).degree()==0\n        R1=rr1*Y+rr0\n        Raw=k2*Y**2+k1*Y+k0\n        Ds=gy(D(Y),Y-s)\n        NH=4*Ds(a)*R1*M-4*R1*M(a)*Ds-Ds(a)*Y*(Y-a)**2*Raw\n        QQ=gy(NH,Y-a)\n        QQ=YR.from_dict({j:ex(v,a*a) for j,v in QQ.items()})\n        assert QQ.get((0,),A.zero)==a*Ds.get((0,),A.zero)*rr0*inv(30)\n        assert not cd(QQ(a*inv(2)),a*a)[1]\n        assert not cd(QQ(a),a*ra)[1]\n        assert max(v.degree() for v in QQ.values())<=8\n        def pair(g0,g1,g2,Q,reducer=lambda f:f):\n            q0,q1,q2,q3,q4=(Q.get((j,),A.zero) for j in range(5))\n            cfs=(g0,g1,g2,-q3,q2,-q1,q0,q4)\n            powers=[]\n            for v in cfs:\n                arr=[A.one]\n                for i in range(6):arr.append(reducer(arr[-1]*v))\n                powers.append(arr)\n            total=A.zero\n            for ex,c in pterms:\n                u=A(c)\n                for col,n in enumerate(ex+(3-sum(ex[3:]),)):\n                    if n:u=reducer(u*powers[col][n])\n                total+=u\n            return reducer(total)\n        H=pair(rr0*a*a,-rr0*a,2*rr0+rr1*a,QQ)\n        assert H.degree()==72,H.degree()\n        H=ex(H,a**6*rr0**3*ra**3)\n        assert H.degree()==27\n        H=H*A(H.LC.inverse())\n        def red(q):return cd(q,H)[1]\n        def rinv(q):\n            r0,r1=H,red(q);t0,t1=A.zero,A.one\n            while r1:\n                f,s=cd(r0,r1);r0,r1,t0,t1=r1,s,t1,t0-f*t1\n            return red(A(r0.LC.inverse())*t0) if r0.degree()==0 else None\n        qv=[red(QQ.get((j,),A.zero)) for j in range(5)]\n        kv=[red(Raw.get((j,),A.zero)) for j in range(3)]\n        assert all(rinv(v) is not None for v in (qv[0],qv[4],red(QQ(a)),kv[2]))\n        def vmul(g,f):\n            y=[A.zero]*(len(f)+len(g)-1)\n            for i,v in enumerate(g):\n                for j,w in enumerate(f):y[i+j]+=v*w\n            return list(map(red,y))\n        def vrem(f,g):\n            f=f[:]; n=len(g)-1; u=rinv(g[-1]);assert u is not None\n            for j in range(len(f)-1,n-1,-1):\n                t=red(f[j]*u)\n                for i in range(n):\n                    f[j-n+i]=red(f[j-n+i]-t*g[i])\n            return (f+[A.zero]*n)[:n]\n        L0=qv[1:]; L1=L0.copy()\n        for j in range(2,-1,-1):L1[j]=red(L1[j]+a*L1[j+1])\n        rv=[red(rr0),red(rr1)]\n        dv=[red(Ds.get((j,),A.zero)) for j in range(5)]\n        Tw=vrem(vrem(vmul(vmul(rv,dv),vmul(L0,L1)),qv),kv)\n        r2,r1,r0=[red(u[0]*Tw[1]-u[1]*Tw[0]) for u in (vrem([A.zero]*j+rv,kv) for j in (2,1,0))]\n        q0,q1,q2,q3,q4=qv\n        g2=pair(r2,-r1,r0,YR.from_dict({(j,):v for j,v in enumerate(qv)}),red)\n        return H.degree(),gcf(H,g2).degree()\n\n    from itertools import combinations\n    from math import prod\n    aa,bb,cc=S.symbols('A B C'); r0=S.symbols('r:4')\n    sf,sg,sy=S.symmetrize(S.prod(aa+bb*(i+j)+cc*i*j for i,j in combinations(r0,2)),*r0,formal=True)\n    assert sg==0\n    pterms=S.Poly(sf,aa,bb,cc,*[i for i,j in sy]).terms()\n    assert len(pterms)==71 and max(sum(i[3:]) for i,w in pterms)==3\n    assert min(i[0]+i[1]+i[6] for i,w in pterms)==3\n    p=113\n    for z in (7,57):\n        P,F,DD=db(p,z)\n        for fac,n in S.factor_list(DD)[1]:\n            assert n==1 and fac.is_irreducible\n            K=FiniteExtension(fac.monic()); assert K.is_Field\n            print(z,fac.degree(),check(p,z,K,K.generator),flush=True)\nproper_nonlocal_lobatto_equal_live10()\n")


if __name__=='__main__':
    main()
