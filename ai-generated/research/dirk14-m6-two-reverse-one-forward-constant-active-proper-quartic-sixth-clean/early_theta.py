#!/usr/bin/env python3
from itertools import combinations
from math import isqrt
from flint import fmpz_mod_poly_ctx,fq_default_poly_ctx,fq_default_ctx
D=[1,-27,225,-825,1485,-1287,429]
P=(202751,202987)
for p in P:
 assert all(p%d for d in range(2,isqrt(p)+1)) and (429*2*3*5*7)%p
 C=fmpz_mod_poly_ctx(p);R=C.gen();Dp=C(D)
 roots=[i for i in range(p) if int(Dp(i))==0]
 assert len(roots)==6 and 0 not in roots and 1 not in roots
 H=1+R*R-4*R;g=-R*(1+R);H4=H**4;xyz=(H,R*H,g)
 W=3*g**4-4*(1+R)*g**3*H+6*R*g*g*H*H
 A=R**3*(2-R)
 guard=(R**3*(R-2)**2*(R-1)*H4,R**3*(R-1)*(2*R-1)**2*H4,R**3*(R-1)*(R+1))
 def prim(pol,a):
    return sum(int(c)*pow(a,i+2,p)*pow(i+2,-1,p) for i,c in enumerate(pol.coeffs()))%p
 total=[0]*3;error=[];dg=[{}, {}, {}]
 for a in roots:
    P0=Dp//(R-a);Ta=prim(P0,a)
    for th in roots:
        if a==th:continue
        Q0=P0//(R-th)
        U0=C([0])
        for b in roots:
            if b in (a,th):continue
            db=(prim(P0//(R-b),a)-Ta*pow(a-b,-1,p))%p
            card=Q0//(R-b)
            U0-=card*pow(db*int(card(b))%p,-1,p)
        assert U0.degree()<=3
        for b in roots:
            if b not in (a,th):
                db=(prim(P0//(R-b),a)-Ta*pow(a-b,-1,p))%p
                assert (int(U0(b))*db)%p==p-1
        for i,den in enumerate(xyz):
            E=[sum(int(Q0[j])*(th*b)**j*den**(4-j) for j in range(5)) for b in xyz]
            G=(W*E[1]-A*H4*E[2],(2*R-1)*H4*E[2]-W*E[0],(2*R-1)*E[1]-A*E[0])[i]
            M,rem=divmod(G,guard[i]);assert rem.is_zero() and M.degree()==(7,7,8)[i]
            lead,fac=M.factor()
            check=C([int(lead)])
            assert all(f.is_irreducible() for f,n in fac)
            for f,n in fac:check*=f**n
            assert check==M and sum(f.degree()*n for f,n in fac)==M.degree()
            good=True
            for f,mul in fac:
                K=fq_default_ctx(modulus=f);T=fq_default_poly_ctx(K);x=T.gen()
                y=K.gen();h=1+y*y-4*y;ga=-y*(1+y);aa=y**3*(2-y)
                ww=3*ga**4-4*(1+y)*ga**3*h+6*y*ga*ga*h*h
                bds=(h,y*h,ga)
                if bds[i].is_zero(): error.append((a,th,i,"den",f.degree()));good=False;continue
                ss=[th*z/bds[i] for z in bds];Q=T([int(c) for c in Q0.coeffs()]);U=T([int(c) for c in U0.coeffs()])
                wv=[Q(z) for z in ss]
                guard_ratio=(aa,2*y-1,(2*y-1)*h**4)[i]
                assert not guard_ratio.is_zero()
                iv=K(1)/guard_ratio
                assert guard_ratio*iv==K(1)
                if i==0: wv[0]=wv[1]*(2*y-1)*iv
                elif i==1:wv[1]=wv[0]*aa*iv
                else:wv[2]=wv[0]*ww*iv
                if any(z.is_zero() for z in ss) or any((ss[j]-ss[k]).is_zero() for j,k in combinations(range(3),2)):
                    error.append((a,th,i,"repeat",f.degree()));good=False;continue
                K3=(x-ss[0])*(x-ss[1])*(x-ss[2])
                V3=T([0])
                for j,z in enumerate(ss):
                    card=x;d=z
                    for k,b in enumerate(ss):
                        if k!=j:card*=x-b;d*=z-b
                    V3+=card*wv[j]/d
                assert V3(0).is_zero() and [V3(z) for z in ss]==wv
                a1,a2=[z for j,z in enumerate(ss) if j!=i]
                strip=(x-a1)*(x-a2)
                V=(Q(a1)*U(a2)*U*x - Q(a1)*a2*U(a2)*U
                   - U(a1)*Q(a2)*U*x + U(a1)*a2*U(a2)*Q
                   + a1*U(a1)*Q(a2)*U - a1*U(a1)*U(a2)*Q)
                V,Rm=divmod(V,strip)
                assert Rm.is_zero()
                def J(f):
                    return T([0]+[c*pow(i+1,-1,p) for i,c in enumerate(f.coeffs())])
                J0=J(V3);J1=J(x*K3)
                qd=Q-V3;xd=x*K3
                Jx=xd*J0+qd*J1
                Cs=[]
                for j,k in combinations(range(3),2):
                    A0,B0=ss[j],ss[k];a0,b0=wv[j],wv[k]
                    J_a=xd*J0(A0)+qd*J1(A0)
                    J_b=xd*J0(B0)+qd*J1(B0)
                    F=(B0-A0)*a0*b0*Jx+Q*(b0*(x-B0)*J_a+a0*(A0-x)*J_b)
                    F,Rm=divmod(F,strip);assert Rm.is_zero() and F.degree()<=7
                    Cs.append(F)
                dg[i][V.degree()]=dg[i].get(V.degree(),0)+1
                if V.is_zero() or V.degree()<2:
                    error.append((a,th,i,"tapdegree",V.degree(),f.degree()));good=False;continue
                st=V
                for E0 in Cs:st=st.gcd(E0)
                cols=[]
                for f0 in Cs:
                    for t0 in (f0%V,x*f0%V):cols.append([t0[k] for k in range(2)])
                full=any(not (a[0]*b[1]-a[1]*b[0]).is_zero() for a,b in combinations(cols,2))
                assert full==(st.degree()==0)
                if st.degree()!=0:
                    good=False
                    error.append((a,th,i,"contact",st.degree(),f.degree(),
                                  [(str(z)) for z in st.coeffs()], [z.degree() for z in Cs]))
            if good:total[i]+=1
 assert total==[30,30,30] and not error
 print(p,"earlier theta: 90 charts; fixed clean pencil degree-two units and independent fourth-head ideal ranks",dg,flush=True)
