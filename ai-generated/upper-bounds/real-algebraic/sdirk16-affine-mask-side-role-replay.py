#!/usr/bin/env python3
"""Guarded regular affine sole-terminal-mask roles with non-old penultimate."""
from sympy import QQ
from sympy.polys.rings import ring
assert __debug__

def symbolic(i_old,t_old=1):
    R,a,*moments=ring("a,m0,m1,m2,m3,m4,m5,m6",QQ)
    P,Y=ring("Y",R.to_domain())
    G=P.ground_new
    D=a**3-7*a*a+10*a-2
    S2=a*a-4*a+2
    H=(a-3)*(a-2)**2*(a-1)**3
    E=4*a**3-24*a*a+39*a-17
    b=2*a-1
    t=(R.one,a,b)[t_old]
    Fs=(a-1)**2*S2*E
    xs=2*D
    cs=3*S2*D
    kn=D*(-Y*Y+4*Y-2)-2*G(3*a-5)*(Y-1)*(Y-G(a))
    n1,n2=kn[1,],kn[2,]
    h=n2-3*D
    cn0,cn1=cs+3*S2*n1/2+S2*h+h,S2*n2-h
    cn=G(cn0)+G(cn1)*Y
    Q=(Y-1)*(Y-G(a))*(Y-G(b))
    QT=Q.exquo(Y-G(t))
    J=lambda p:P.from_dict({(j+1,):c/(j+1)for (j,),c in p.items()})
    mu=lambda p:J(p)-p
    M=lambda p:sum(c*moments[j]for (j,),c in p.items())
    Del=lambda p:M((Y-G(t))*mu(p))
    assert G(cs)*mu(kn)+cn*kn==2*G(H)*Q
    assert cn.evaluate(Y,R.one)==(a-3)*S2*(4*a*a-7*a+1)
    assert cn.evaluate(Y,b)==-D*(2*a**3-14*a*a+23*a-9)
    assert cn.evaluate(Y,a)==(2-a)*(a**5-14*a**4+60*a**3-90*a*a+45*a-6)
    kt=kn.evaluate(Y,t)
    m=E if t_old==2 else R.one
    assert kt==(D,-D*S2,-S2*E)[t_old]
    reduced_kt=kt.exquo(m)
    cnm=G(m)*cn
    kd=G(n1+n2*t)+G(n2)*Y
    rho_n=(cn*kd-2*G(H)*QT).exquo(G(reduced_kt))
    if t_old==2:
        assert (Y-G(b))*rho_n==G(3*D)*mu(kn)-G(E)*cn
        assert rho_n[2,]==D*n2
        assert E.gcd(E.diff(a))==E.gcd((a-1)*D*S2*n2)==R.one
        # F at e=0 is rho_n^2 times a moment scalar.  m5=1 and other
        # moments zero gives ell_0=0 and ell_1=-1/4, hence scalar -1/16.
        assert Q.get((3,),R.zero)==1
        assert ((Y-G(b))*mu(Q)).get((5,),R.zero)==QQ(1,4)
    d0,d1,d2=Del(QT),Del(Q),Del(Y*Q)
    Dp=G(d2)-G(d1)*Y
    Ep=cnm*G(d0)+rho_n*G(d1)
    A=[M(Y**j*QT)for j in range(3)]
    q=[M(Y**j*Q)for j in range(4)]
    B=[G(q[j+1])-G(q[j])*Y for j in range(3)]
    aa=[cnm*G(A[j])+rho_n*G(q[j])for j in range(3)]
    L=[cnm*(Dp*G(A[j])-G(d0)*B[j])+rho_n*G(d2*q[j]-d1*q[j+1]) for j in range(3)]
    assert L==[Dp*aa[j]-Ep*B[j]for j in range(3)]
    assert all(f.degree()<=2 for f in L)
    F=L[0]*L[2]-L[1]*L[1]
    Mz,Nz=L[0]*B[1]-L[1]*B[0],L[0]*B[2]-L[1]*B[1]
    alpha=G(A[0])*B[1]-G(A[1])*B[0]
    beta=G(A[2])*B[0]-G(A[1])*B[1]+Y*alpha
    U=aa[0]*B[1]-aa[1]*B[0]
    Wq=cnm*G(A[0]*A[2]-A[1]*A[1])+rho_n*(G(A[0]*q[2]+A[2]*q[0]-2*A[1]*q[1])-alpha)
    assert Mz==Dp*U
    Rn=Dp*(U*kd+G(kt)*Wq)-G(kt)*Ep*beta
    W=Rn+G(n2)*(Nz-Y*Mz)
    DD=2*G(H)*((G(QT[1,])+Y)*Mz+Nz)-G(n2)*(G(cn0)*Mz+G(cn1)*Nz)-G(cn1)*Rn-G(reduced_kt)*Ep*U
    assert W.degree()<=3 and DD.degree()<=2
    def oldmodel(r):
        F=G(S2*E*r.evaluate(Y,R.one))*Q.exquo(Y-1)
        F+=G(2*E*r.evaluate(Y,a))*Q.exquo(Y-G(a))
        F-=G(D*r.evaluate(Y,b))*Q.exquo(Y-G(b))
        U=(kn*F-2*G(D*Fs)*r).exquo(Q)
        B=cn*U-2*G(H)*F
        if t_old==2:
            # At E_b=0 the correction numerator is D S2 r(b) rho_n.
            (B-G(D*S2*r.evaluate(Y,b))*rho_n).exquo(G(E))
        return U,B
    p2=3*a-5
    pn=G(2*(a-2)*(a-1)*(2*a-3))-G(2*(a+1)*p2)*Y+G(p2)*Y*Y
    ux1=-3*(a-1)*(2*a*a-10*a+11)
    UX,BX=oldmodel(J(Y*kn))
    XX=4*D*H*Fs
    assert G(XX)*pn==G(4*E)*(G(XX)*Y+BX)
    assert XX*ux1==2*E*cs*UX[1,]
    i=(R.one,a,b)[i_old]
    al=G(mu(Y*kn).evaluate(Y,i))-Y*G(mu(kn).evaluate(Y,i))
    be=G(mu(mu(kn)).evaluate(Y,i))
    scale=D*H*(a-1)**2*S2
    ps=[]
    for j in range(5):
        _,B=oldmodel(Y**j)
        Ai=B*al-G(scale*i**j)*pn
        Bi=B*be-G(scale*i**j)*(G(4*E)-pn)
        g=G(cs)*Bi*W-Ai*DD
        assert g.degree()<=5
        ps.append(g)
    A,t0=ring("a",QQ)
    guards=(t0-1,t0-2,t0-3,3*t0-5,t0**3-7*t0*t0+10*t0-2,t0*t0-4*t0+2,4*t0**3-24*t0*t0+39*t0-17)
    def group(v):
        data={}
        for (j,*m),c in v.items():
            data.setdefault(tuple(m),{})[(j,)]=c
        return {m:A.from_dict(p)for m,p in data.items()}
    def sat(Q,d):
        rows=[group(f.get((j,),R.zero))for f in Q for j in range(d+1)]
        factors=[]
        for g in guards:
            n=0
            while True:
                qr=[{m:p.div(g)for m,p in row.items()}for row in rows]
                if any(r for row in qr for q,r in row.values()):break
                rows=[{m:q for m,(q,r)in row.items()}for row in qr];n+=1
            factors.append(n)
        out=[R.from_dict({(b,)+m:c for m,p in row.items()for (b,),c in p.items()})for row in rows]
        return [out[k:k+d+1]for k in range(0,len(out),d+1)],factors
    Fs,sg=sat([F],4)
    Gs,sh=sat(ps,5)
    assert sg==[0,0,0,0,0,0,0] and sh==[2,0,0,0,2,2,int(i_old==2)]
    fdeg,gdeg=((18,27-3*(i_old==2)),(14,20+(i_old==2)),(20,23+4*(i_old==1)))[t_old]
    assert all(p.degree(a)==fdeg for p in Fs[0])
    assert all(p.degree(a)==gdeg for g in Gs for p in g)
    return Fs[0],Gs

def prove_saturation(F,G,i_old,t_old=1):
    from math import comb
    from functools import lru_cache
    R=F[0].ring; a=R.gens[0]
    D=a**3-7*a*a+10*a-2
    S2=a*a-4*a+2
    cs=3*S2*D
    n1=4*D+2*(3*a-5)*(a+1)
    n2=-D-2*(3*a-5)
    h=n2-3*D
    cn0,cn1=cs+3*S2*n1/2+S2*h+h,S2*n2-h
    A,u=ring("a",QQ)
    def divisible(p,g,n):
        gs={}
        for (j,*e),c in p.items():
            gs.setdefault(tuple(e),{})[(j,)]=c
        for v in gs.values():
            A.from_dict(v).exquo(g**n)
    def move(coeff,mid,den):
        d=len(coeff)-1
        return [sum(comb(k,j)*coeff[k]*mid**(k-j)*den**(d-k)for k in range(j,d+1))
                for j in range(d+1)]
    low=[2,2,2,3,4]
    unit=[2,2,2,3,4,5]
    gs=[
      (u-1,-cn0,cn1,3,[6,6,6,9,12],[9,9,9,9,12,15],18),
      (u-2,-cn0,cn1,2,[4,4,4,6,8],[6,6,6,6,8,10],12),
      (u-3,-cn0,cn1,1,[4,3,2,3,4],[4,3,3,3,4,5] if i_old==2 else [5,4,3,3,4,5],8 if i_old==2 else 10),
      (4*u*u-7*u+1,R.one,R.one,1,low,[1,1,2,3,4,5] if i_old==2 else unit,2 if i_old==2 else 4)]
    Gb=2*u**3-14*u*u+23*u-9
    if i_old==2:gs.append((Gb,2*a-1,R.one,1,low,unit,4))
    if t_old==2:
        Ga=u**5-14*u**4+60*u**3-90*u*u+45*u-6
        p2=[8,7,6,6,8,10] if i_old==1 else [7,6,6,6,8,10]
        same=[1,1,2,3,4,5]
        gs=[gs[0],
          (u-2,-cn0,cn1,2,[6,5,4,6,8],p2,16 if i_old==1 else 14),
          (u-3,-cn0,cn1,1,[4,3,2,3,4],[4,3,3,3,4,5] if i_old==1 else [5,4,3,3,4,5],8 if i_old==1 else 10),
          (4*u*u-7*u+1,R.one,R.one,1,low,same if i_old==1 else unit,2 if i_old==1 else 4),
          (Ga,a,R.one,1,low,unit if i_old==1 else same,4 if i_old==1 else 2)]
        e=4*u**3-24*u*u+39*u-17
        old_factors=[g for g,*_ in gs]+[e]
        assert all(g.gcd(h)==A.one for j,g in enumerate(old_factors) for h in old_factors[:j])
    if not t_old:
        Ga=u**5-14*u**4+60*u**3-90*u*u+45*u-6

        weak=[1,1,2,3,4,5]
        p2=[7,6,6,6,8,10] if i_old==2 else [8,7,6,6,8,10]
        gs=gs[:1]+[
          (u-2,-cn0,cn1,2,[6,5,4,6,8],p2,14 if i_old==2 else 16),
          (u-3,-cn0,cn1,1,low,[3,3,3,3,4,5],6),
          (Ga,a,R.one,1,low,weak if i_old==2 else unit,2 if i_old==2 else 4),
          (Gb,2*a-1,R.one,1,low,unit if i_old==2 else weak,4 if i_old==2 else 2)]
    assert all(cn1.evaluate(a,j)!=0 for j in (1,2,3))
    for g,mid,den,h,fv,pv,expected in gs:
        for arr,bounds in [(F,fv)]+[(P,pv)for P in G]:
            for j,(X,v) in enumerate(zip(move(arr,mid,den),bounds)):
                assert v>=j*h
                divisible(X,g,v-j*h)
        rows=[[999]*j+A[::-1]+[999]*(k-1-j)for A,k in ((fv,5),(pv,4))for j in range(k)]
        @lru_cache(None)
        def val(mask):
            if not mask:return 0
            row=rows[9-mask.bit_count()]
            return min(row[j]+val(mask^(1<<j))for j in range(9)if (mask>>j)&1)
        assert val((1<<9)-1)-20*h==expected
    print("Exact old resultant valuations >=",",".join(str(p[-1])for p in gs),flush=True)
    return [([int(g.get((j,),0))for j in range(g.degree()+1)],n) for g,*_,n in gs]
from pathlib import Path
from runpy import run_path
from sys import argv
base=Path(__file__).resolve().parent
def audit(u,linked_data,i_old,t_old=1):
    Ball,one,zero,peval,sep,margin,add,mul,scale,sub,cover,tighten,M,hull,mu,quo=(u[k]for k in
      ("Ball","one","zero","peval","sep","margin","add","mul","scale","sub","cover","tighten","M","hull","mu","quo"))
    F,G=symbolic(i_old,t_old)
    factors=prove_saturation(F,G,i_old,t_old)
    pw=[[v**j for j in range(5)]for v in (M([zero]*i+[one])for i in range(7))]
    def enc(p):
        if not p:return [zero]
        out=[zero]*(p.degree(p.ring.gens[0])+1)
        for (j,*exp),c in p.items():
            w=one*int(c.numerator)/int(c.denominator)
            for i,k in enumerate(exp):w*=pw[i][k]
            out[j]+=w
        return out
    F=list(map(enc,F))


    if t_old==2:
        tb=[-one,2*one]
        tbsq=mul(tb,tb)
        rr=[add([r0],scale(tb,r1),scale(tbsq,r2))for r0,r1,r2 in zip(u["R0"],u["R1"],u["R2"])]
    elif t_old==1:
        rr=[list(j)for j in zip(u["R0"],u["R1"],u["R2"])]
    else:
        rr=[[v]for v in u["RT"](one)]
    P=[add(*(mul(r,enc(g[j]))for r,g in zip(rr,G)))for j in range(6)]
    fdeg,pdeg=((18,27-3*(i_old==2)),(14,22+(i_old==2)),(20,25+4*(i_old==1)))[t_old]
    assert list(map(len,F))==[fdeg+1]*5 and list(map(len,P))==[pdeg+1]*6
    ap=u["ap"]
    res=ap["polynomial_det"](ap["sylvester"](F,P))


    assert len(res)==1+5*fdeg+4*pdeg
    sep(res[-1])

    factors=[([one*c for c in p],n)for p,n in factors]
    c_factors=factors[3:]
    if t_old==2:
        # P_5 maps the quartic lattice (1,Y,rho_n/E_b,Y rho_n/E_b)
        # into E_b^2 times itself.  E_b^8 is not a restored C fibre.
        eb=[-17*one,39*one,-24*one,4*one]
        factors=factors+[(eb,8)]
    for cut,n in factors:
        for _ in range(n):
            forward=quo(res,cut)
            if t_old==1:
                res=forward
            else:
                reverse=quo(res[::-1],cut[::-1])[::-1]
                ends=[(max(x.lo,y.lo),min(x.hi,y.hi))for x,y in zip(forward,reverse)]
                assert all(l<=r for l,r in ends)
                res=[Ball(l,r)for l,r in ends]
    assert len(res)==1+5*fdeg+4*pdeg-sum((len(cut)-1)*n for cut,n in factors)
    assert len(res)==(133-6*(i_old==2),111-2*(i_old==2),117+10*(i_old==1))[t_old]
    sep(res[-1])
    aa=cover(res,75 if t_old==1 else 90)
    if t_old==2:
        # Certify the gcd after exact deflation by evaluation of the
        # degree-two remainder on the three separately covered E_b roots.
        rem=res[:]
        for j in range(len(rem)-1,2,-1):
            c=rem[j]/eb[3]
            for k in range(3):rem[j-3+k]-=c*eb[k]
        e_boxes=[tighten(eb,r) or r for r in cover(eb,110)]
        assert len(e_boxes)==3
        for r in e_boxes:sep(peval([39*one,-48*one,12*one],r))
        res_margins=[margin(sep(peval(rem[:3],r)))for r in e_boxes]
        gap=min(max(r.lo-v.hi,v.lo-r.hi)for r in e_boxes for v in aa)
        assert gap>0
        print("Coprime E_b remainder on all 3 roots; strict dyadic lower exponents",
              min(res_margins).bit_length()-Ball.bits-2, "and disjoint-box gap",gap.bit_length()-Ball.bits-2,flush=True)
    cc=[cover(g,95)for g,_ in c_factors]
    new_role=(t_old,i_old) in ((0,2),(2,0),(2,1))
    if new_role:
        assert list(map(len,cc))==([5,3] if not t_old else [2,5])
        print("Old-parameter covers for terminal/third indices",t_old,i_old,":",len(aa), *map(len,cc),flush=True)
    else:
        count_old,special_count={(1,0):(61,[2]),(1,2):(60,[2,3]),(0,1):(61,[5,3])}[t_old,i_old]
        assert len(aa)==count_old and list(map(len,cc))==special_count
    c_overlaps=0
    bad=[]; nums=[0,0,0,0]
    poly_margins,graph_margins=[],[]
    graphs=[0,0]
    special_y=[0]*len(cc)
    def ff(v):return (v.lo+v.hi)/(2*Ball.unit)
    special=[(box,q,k)for k,((q,_),row)in enumerate(zip(c_factors,cc))for box in row]
    for r0,proj,which in [(box,res,-1)for box in aa]+special:
        a=tighten(proj,r0)
        if a is None:a=r0
        if new_role:
            c_values=[peval(g,a)for g,_ in c_factors]
            if which<0:
                # An ordinary box always lifts the undivided quartic.
                c_overlaps+=any(v.contains0() for v in c_values)
            else:
                sep(c_values[1-which])
        guards=(a-1,a-2,a-3,3*a-5,a**3-7*a*a+10*a-2,a*a-4*a+2,4*a**3-24*a*a+39*a-17)
        if any(g.contains0()for g in guards):
            bad.append(("old guard",ff(a), (a.hi-a.lo)/Ball.unit)); continue
        old=(one,a,2*a-one)
        T=old[t_old]
        QT=hull(old[:t_old]+old[t_old+1:])
        K,C,gamma,Q,model,_=linked_data(u,old)
        if t_old==2:
            k=sep(-(a*a-4*a+2)*(4*a**3-24*a*a+39*a-17)/(2*(a**3-7*a*a+10*a-2)))
        else:
            k=sep(peval(K,T)) if t_old else one/2
        q=[M([zero]*j+Q)for j in range(4)]
        A0=[M([zero]*j+QT)for j in range(3)]
        f=mu(K)
        omega=u["omega_polynomial"](q,lambda x,y:x*y,lambda x,y:x-y)

        Phi=quo(add(scale(mul(C,omega),k),scale(f,peval(omega,T))),[-T,one])
        rho=scale(sub(mul(C,[K[1]+T*K[2],K[2]]),scale(QT,gamma)),one/k)
        Del=lambda g:M(mul([-T,one],mu(g)))
        s0,s1,s2=Del(QT),Del(Q),Del([zero]+Q)
        Dp=[s2,-s1]
        E=add(scale(C,s0),scale(rho,s1))
        aa0=[add(scale(C,A0[j]),scale(rho,q[j]))for j in range(3)]
        bb0=[[q[j+1],-q[j]]for j in range(3)]
        L=[sub(mul(Dp,aa0[j]),mul(E,bb0[j]))for j in range(3)]
        assert all(all(v.contains0()for v in l[3:])for l in L)
        L=[l[:3]for l in L]
        if which>=0:
            # At the reinserted C(i)=0 fibres all three L_j share y-i.
            i_special=old[(1+which,2*which,which)[t_old]]
            L=[quo(l,[-i_special,one])for l in L]
        Fy=sub(mul(L[0],L[2]),mul(L[1],L[1]))
        loadp=[peval(p,a)for p in P]
        if not margin(Fy[-1]):
            bad.append(("F lead",ff(a),ff(Fy[-1])));continue
        yb=cover(Fy,68 if t_old==1 else 80)
        nums[0]+=len(yb)
        if which>=0:
            if t_old!=2:assert len(yb)==2
            special_y[which]+=len(yb)
        JX=[zero,zero]+[v/(j+2)for j,v in enumerate(K)]
        Ux,Bx=model(JX);p=add([zero,one],Bx)
        R=u["RT"](T);Ur,Br=model(R)
        i=old[i_old]
        Ri=peval(R,i)
        ff0=peval(JX,i)-i*peval(K,i)
        ff1=peval(f,i)
        gg0=peval(mu(f),i)
        for y0 in yb:
            y=tighten(Fy,y0)
            if y is None:y=y0
            mp=margin(peval(loadp,y))
            if mp:
                nums[1]+=1
                poly_margins.append(mp)
                continue
            Cy,fy,oy=(peval(g,y)for g in (C,f,omega))
            Ay=fy*peval(Dp,y)*omega[2]-k*oy*peval(E,y)
            ai= peval(Br,y)*(ff0-y*ff1)-Ri*peval(p,y)
            bi= peval(Br,y)*gg0-Ri*(one-peval(p,y))
            SX=p[2]*ai+(Ux[1]+peval(p,y))*bi
            if margin(Ay) and (t_old==1 or not margin(SX) or margin(Ay)>Ball.unit//(1<<80)):
                z=T+peval(Dp,y)*peval(Phi,y)/Ay
                nums[2]+=1
                graphs[0]+=1
            elif margin(SX):
                ix=(p[1]+2*p[2]*(y+1))*ai+(y+Ux[0]+Ux[1]*(y+2))*bi
                z=y+2-ix/SX
                nums[2]+=1
                graphs[1]+=1
            else:
                bad.append(("graph pivot",ff(a),ff(y),ff(Ay),ff(SX)));continue
            sy=Cy*oy
            N0=sy*peval(K,z)+fy*peval(omega,z)
            d=sub(scale(f,sy),scale(mul(C,omega),fy))
            dq=quo(d,[-y,one])
            d0=peval(dq,z)
            LX=p[1]+p[2]*(y+z);LR=Br[1]+Br[2]*(y+z)
            HX=y+peval(Ux,z)+(z-y-2)*peval(p,y)
            TR=peval(Ur,z)+(z-y-2)*peval(Br,y)
            cuts=[LX*N0+HX*d0,LR*N0+TR*d0,LX*ai+HX*bi,LR*ai+TR*bi]
            mg=max(map(margin,cuts))
            if mg:
                nums[3]+=1
                graph_margins.append(mg)
                continue
            bad.append(("unseparated",ff(a),ff(y),ff(z),[ff(c)for c in cuts],(a.hi-a.lo)/Ball.unit))

    if new_role:
        assert not bad and nums[0]==nums[1]+nums[2] and nums[2]==nums[3],(nums,graphs,special_y,bad)
        if t_old==2:
            print(f"Affine sole mask T=b / third {'a' if i_old==1 else '1'} / non-old penultimate:",len(aa),"+2+5 old boxes;",
                  nums[0],"y lifts;",nums[1],"polynomial cuts and",nums[3],"graph cuts.")
            print("Support and first-row graphs used:",graphs,"; first-clock boxes by C(1), C(a) fibres:",special_y)
        else:
            assert special_y==[10,6]
            print("Affine sole mask T=1 / third b / non-old penultimate:",len(aa),"+5+3 old boxes;",
                  nums[0],"y lifts;",nums[1],"polynomial cuts and",nums[3],"graph cuts.")
            print("Support and first-row graphs used:",graphs,"; first-clock boxes by C(a), C(b) fibres:",special_y)
        print("Ordinary boxes touching a C-root enclosure (lifted without deflation):",c_overlaps)
        print("Strict dyadic lower exponents for polynomial and graph cuts:",
              [min(m).bit_length()-Ball.bits-2 if m else None for m in (poly_margins,graph_margins)])
        return
    expect={(1,0):([237,172,65,65],[56,9],[4]),
            (1,2):([242,176,66,66],[60,6],[4,6]),
            (0,1):([247,182,65,65],[58,7],[10,6])}[t_old,i_old]
    assert (nums,graphs,special_y)==expect and not bad,(nums,graphs,special_y,bad)
    if not t_old:
        assert min(poly_margins)>Ball.unit//(1<<30) and min(graph_margins)>32*Ball.unit
        print("Affine sole mask T=1 / third a / non-old penultimate: 61+5+3 old boxes, 247 y lifts, 182 polynomial cuts and 65 graph cuts.")
        print("Support and first-row graphs used:",graphs,"; first-clock boxes by C(a), C(b) fibres:",special_y)
        print("Minimum cut lower bounds >2^-30 (polynomial) and >2^5 (graph).")
    elif i_old==0:
        print("Affine sole mask T=a / third 1 / non-old penultimate: 61+2 old boxes, 237 y lifts, 172 polynomial cuts and 65 graph cuts.")
        print("Support and first-row graphs used:",graphs,"; first-clock boxes in the two C(1) fibres:",special_y[0])
    else:
        print("Affine sole mask T=a / third b / non-old penultimate: 60+2+3 old boxes, 242 y lifts, 176 polynomial cuts and 66 graph cuts.")
        print("Support and first-row graphs used:",graphs,"; first-clock boxes by C(1), C(b) fibres:",special_y)
        print("Strict dyadic lower exponents for polynomial and graph cuts:",
              [min(m).bit_length()-Ball.bits-2 for m in (poly_margins,graph_margins)])

if __name__=="__main__":
    modes={(): ((0,1),), ("--third-b",): ((2,1),), ("--both",): ((0,1),(2,1)),
           ("--terminal-one-third-a",): ((1,0),), ("--terminal-one-third-b",): ((2,0),),
           ("--terminal-b-third-one",): ((0,2),), ("--terminal-b-third-a",): ((1,2),)}
    assert tuple(argv[1:]) in modes
    run_path(str(base/"sdirk16-triple-port.py"))
    from witness import Ball
    saved=Ball.bits,Ball.unit
    try:

        deep=modes[tuple(argv[1:])][0][1]!=1
        Ball.bits=2304 if deep else 896
        Ball.unit=1<<Ball.bits
        p=run_path(str(base/"sdirk16-nonsparse-linked-one-old-penultimate.py"))
        if deep:
            p["prepare"](radius_bits=1700,rounds=24)
        else:
            p["prepare"]()
        u=p["prepare"].__globals__
        u["u"]["omega_guard"]()
        h=run_path(str(base/"sdirk16-affine-masked-terminal-hankel.py"))
        for i_old,t_old in modes[tuple(argv[1:])]:
            audit(u,h["linked_data"],i_old,t_old)
    finally:
        Ball.bits,Ball.unit=saved
