"""Diagnostic and certified finite fibers for the actual sixth signed reads."""
from outer import *
from flint import fq_default_ctx,fq_default_poly_ctx,fmpz_mod_poly_ctx
from exact_guards import ordg_bound
from grade5 import grade5
from recover import recover,nodal_matrix
from collections import defaultdict

def frame(p,u0,ga,th0,zz,K,P):
    vals={0:th0,1:K(u0),2:ga,3:zz}
    def pf(F,j=4):
        pg=F.degrees()
        if pg[j]<0:return P(0)
        pp={}
        for i,v in vals.items():
            if i!=j:
                aa=[K(1)]
                for _ in range(pg[i]):aa.append(aa[-1]*v)
                pp[i]=aa
        A=[K(0) for _ in range(pg[j]+1)]
        for ix,v in F.to_dict().items():
            val=K(int(v.numerator)*pow(int(v.denominator),-1,p)%p)
            for i,aa in pp.items():val*=aa[ix[i]]
            A[ix[j]]+=val
        return P(A)
    return pf

def zroot(A):return -A[0]/A[1]
def foldmax(P,fs):
    D=P(0)
    for f in fs:D=D.gcd(f)
    return D
def cprod(a,b):
    return tuple(a[i]*b[j]-a[j]*b[i] for i,j in ((1,2),(2,0),(0,1)))
def polynomial_at_field(F,v):
    p=v-v
    for c0 in reversed(F.coeffs()):p=p*v+c0
    return p

def ratios(P,Gu,Sn,F,MM,deps,GG,p,u0):
    HV,data=deps
    d2,d1,d0,l0,l1,E,Kpol,Qh,*_=gauge()
    x=1-g;c=red(x-g*u);k=red(1+2*u-u*u)
    guards=Gu
    cm=list(P)
    root_summary=defaultdict(list)
    for f,ee in GG.factor()[1]:
        K=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)(list(map(int,f.coeffs()))),var='g')
        FP=fq_default_poly_ctx(K);Gm=K.gen(); X=FP.gen()
        fz=frame(p,u0,Gm,K(0),K(0),K,FP)
        qP=[fz(f0,0) for f0 in P.values()]
        Q=foldmax(FP,qP)
        ulead=any(h.degree()==f0.degrees()[0] for h,f0 in zip(qP,P.values()))
        # Need at least one full parent regardless GCD.
        assert ulead and Q.degree()>0
        qf=Q.factor()[1]
        assert len(qf)==1 and qf[0][0].degree()==1
        for q,e in qf:
            th0=zroot(q)
            fz=frame(p,u0,Gm,th0,K(0),K,FP)
            rf={i:fz(v,3) for i,v in F.items()}
            rz=foldmax(FP,rf.values())
            zlead=any(v.degree()==F[i].degrees()[3] for i,v in rf.items())
            gsr=tuple(n for h,n in zip(Gu,Sn) if fz(h)[0]==0)
            if not zlead:
                root_summary[('lost ratio leading',gsr,rz.degree())].append((f.degree(),e,ee));continue
            if rz==1:
                root_summary[('no ratio',gsr)].append((f.degree(),e,ee));continue
            if not rz:
                root_summary[('ratio unconstrained',gsr)].append((f.degree(),e,ee));continue
            for zz,r0 in rz.factor()[1]:
                if zz.degree()!=1:
                    root_summary[('nonlinear ratio',zz.degree(),gsr)].append((f.degree(),e,ee));continue
                zr=zroot(zz)
                fz=frame(p,u0,Gm,th0,zr,K,FP)
                Mat=[[fz(a)[0] for a in row] for row in MM]
                cs=[cprod(v,w) for v,w in combinations(Mat,2)]
                piv=next((v for v in cs if any(w!=0 for w in v)),None)
                if piv is None:
                    root_summary[('shape rank<2',gsr)].append((f.degree(),e,ee));continue
                if any(sum((a*b for a,b in zip(v,piv)),K(0))!=0 for v in Mat):
                    root_summary[('no shape',gsr)].append((f.degree(),e,ee));continue
                sH=FP(0);FM=FP(0);HR=FP(0)
                for A0,(Sp,Fp,Hp,Rp) in zip(piv,data):
                    sH+=A0*fz(Sp); FM+=A0*fz(Fp); HR+=A0*fz(Hp)
                HV0=fz(HV)[0]
                ell=fz(ev(L4,s))
                xv,cv,kv,gv=fz(x)[0],fz(c)[0],fz(k)[0],Gm
                Bx=fz(at(E,4,x))[0]
                Ph=HV0*FM*FM*ell+Bx*Bx*sH*HR
                V=X/gv
                HH=(-V**3+9*V*V-18*V+6)/8
                BQ=fz(E)*fz(Qh)
                d20=fz(d2)[0]
                assert d20 != 0
                N4=BQ/d20
                J,rest=divmod(gv*Bx*sH-HH*FM,N4)
                assert not rest and J.degree()<=1
                pad=BQ*(X-xv)*(X-cv)
                y,rem=divmod(Ph,pad)
                assert not rem and y.degree()<=2
                DS=(gv*gv*fz(d0)[0]-th0)/(gv*gv)
                hh=(8*V-56)*DS-9*(fz(l0)[0]+fz(l1)[0]*V)
                hp=-9*ell-DS*(V**4-16*V**3+72*V*V-96*V+24)
                # Source equations remain signed when physical h6=0, without
                # using any of these residues as a source nonzero claim.
                rv=gv*Bx*hh*sH-hp*FM
                rs=Bx*hp*HR+gv*hh*HV0*FM*ell
                rp=gv**4*hh*J+9*d20*FM
                assert rp.degree()<=2
                if y.degree()!=2 and rp.degree()!=2:
                    root_summary[('lost nodal+sixth leading',gsr,y.degree(),rp.degree())].append((f.degree(),e,ee));continue
                if y.degree()!=2 and not gsr:
                    state,W= recover(sH,FM,N4*(X-xv)*(X-cv),K,FP,xv,cv,kv)
                    print('independent monic nodal recovery',f.degree(),f,state,flush=True)
                    if state=='inconsistent':
                        root_summary[('regular nodal linear exclusion',)].append((f.degree(),e,ee));continue
                    if state=='solved':
                        y=W
                gV=y.gcd(rv).gcd(rs).gcd(rp)
                if gV==1:
                    root_summary[('sixth paid exclusion',gsr)].append((f.degree(),e,ee));continue
                if not gsr:
                    N=nodal_matrix(sH,FM,N4*(X-xv)*(X-cv),K,FP,xv,cv,kv) if y.degree()!=2 else None
                    cc=grade5(gv,fz(Qh),rp if N is not None else y,FP,K,p,FM,sH,Bx,fz(l0)[0],fz(l1)[0],DS,None,gV,nodal=N)
                    print('actual regular F5 orientations',f.degree(),f,cc,flush=True)
                    if all(a.startswith('excluded') for a in cc):
                        root_summary[('regular F5 exclusion',)].append((f.degree(),e,ee));continue
                root_summary[('sixth remaining',gsr,gV.degree())].append((f.degree(),e,ee))
    assert sum(a*c for v in root_summary.values() for a,b,c in v)==240
    for k,v in sorted(root_summary.items(),key=lambda q:str(q[0])):
        print('residue type',k,'n',len(v),'weight',sum(a*c for a,b,c in v),'degrees',v,flush=True)

def preliminary(P,Gu,Sn,p,u0):
    N=nmod_mpoly_ctx.get(('theta','g'),p)
    PF={i:nmod_ab(F,N,p,u0) for i,F in P.items()}
    assert all(PF[i].degrees()==(A.degrees()[0],A.degrees()[2]) for i,A in P.items())
    labels=list(P); js=[(0,1),(0,2),(0,4),(0,6),(3,6)]
    D=nmod_poly([],p)
    for ni,nj in js:
        i,j=labels[ni],labels[nj]
        n,m,cap,*_=lower_estimates(P[i],P[j])
        A=asuni(PF[i].resultant(PF[j],0),p)
        assert A.degree()==cap
        if ni==0 and nj==1:
            g0=nmod_poly([0,1],p)
            gpow=g0**112
            assert not(A%gpow)
            A//=gpow
            assert A.degree()==1266 and A[0]
        D=D.gcd(A)
        print('exact-degree outer then combined residue',i,j,cap,D.degree(),flush=True)
    return D
if __name__=='__main__':
    P,Gu,Sn,F,M,D=prim()
    p,u0=977,754
    q3=fmpq_poly([2,-1,-4,1])
    assert q3.factor()[1]==[(q3,1)]
    assert fmpz(p).is_prime() and (u0**3-4*u0*u0-u0+2)%p==0 and (3*u0*u0-8*u0-1)%p!=0
    ordg_bound(P[(1,2,3)],P[(1,2,4)],112)
    res=preliminary(P,Gu,Sn,p,u0)
    assert res.degree()==240
    for I in combinations(range(len(M)),3):
        if I not in F:
            q=minor(M,I)
            if q:F[I]=defl(q,Gu)[0]
    ratios(P,Gu,Sn,F,M,D,res,p,u0)
