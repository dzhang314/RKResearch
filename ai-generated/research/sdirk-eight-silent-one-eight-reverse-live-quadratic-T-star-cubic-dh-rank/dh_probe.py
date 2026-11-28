"""Exact original D_h cross-product deflation and five reduced rank fields."""
from pathlib import Path
import sys

sibling = (Path(__file__).resolve().parent.parent /
           "sdirk-eight-silent-one-eight-reverse-live-quadratic-T-star-cubic-symmetric-finite")
if sibling.is_dir():
    sys.path.insert(0, str(sibling))

from sixth_local import *
from collections import Counter

def rank(A,K,n):
    R=[];pi=[];ids=[]
    for i,row in enumerate(A):
        v=list(row[:n])
        for w,j in zip(R,pi):v=[a-v[j]*b for a,b in zip(v,w)]
        j=next((j for j,a in enumerate(v) if a!=0),None)
        if j is not None:
            q=v[j];R.append([a/q for a in v]);pi.append(j);ids.append(i)
    return len(pi),tuple(ids),tuple(pi)

def data_for(wanted=('D_s',)):
    Ps,Gu,Sn,F,M,D=prim()
    p,u0=977,754
    q3=fmpq_poly([2,-1,-4,1])
    assert q3.factor()[1]==[(q3,1)] and fmpz(p).is_prime()
    assert (u0**3-4*u0*u0-u0+2)%p==0 and (3*u0*u0-8*u0-1)%p!=0
    ordg_bound(Ps[(1,2,3)],Ps[(1,2,4)],112)
    GG=preliminary(Ps,Gu,Sn,p,u0)
    assert GG.degree()==240
    for I in combinations(range(len(M)),3):
        if I not in F:
            q=minor(M,I)
            if q:F[I]=defl(q,Gu)[0]
    residues=[]
    for fp,e0 in GG.factor()[1]:
        K=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)(list(map(int,fp.coeffs()))),var='g')
        FP=fq_default_poly_ctx(K);G=K.gen()
        fz=frame(p,u0,G,K(0),K(0),K,FP)
        PP=[fz(v,0) for v in Ps.values()]
        assert any(f.degree()==V.degrees()[0] for f,V in zip(PP,Ps.values()))
        Qq=foldmax(FP,PP)
        ths=Qq.factor()[1]
        assert len(ths)==1 and ths[0][0].degree()==1
        for th,et in ths:
            th0=zroot(th)
            fz=frame(p,u0,G,th0,K(0),K,FP)
            fs=[fz(v,3) for v in F.values()]
            guards=tuple(n for n,v in zip(Sn,Gu) if fz(v)[0]==0)
            if guards!=wanted:continue
            assert any(v.degree()==f.degrees()[3] for v,f in zip(fs,F.values()))
            z0=foldmax(FP,fs)
            if z0==1:continue
            zs=z0.factor()[1]
            assert len(zs)==1 and zs[0][0].degree()==1
            for zc,ez in zs:
                residues.append((p,u0,K,FP,G,th0,zroot(zc),fp,e0,et,ez))
    return M,D,Gu,Sn,residues

def products(M,Gu,Sn):
    Dh=Gu[Sn.index('D_s')]
    out={}
    for i,j in combinations(range(len(M)),2):
        C0=tuple(map(red,cprod(M[i],M[j])))
        if not any(C0):continue
        D=C0;n=0
        while True:
            res=[gdiv(a,Dh) if a else (zero,zero) for a in D]
            if any(b for a,b in res):break
            E=tuple(a for a,b in res)
            assert any(E)
            assert all(red(a*Dh)==b for a,b in zip(E,D))
            D=E;n+=1
        assert n==0
        out[i,j]=(D,n)
        print('original exact Dh cross divisor',i,j,n,flush=True)
    assert len(out)==15
    return out

def audit(M,D,Gu,Sn,residues):
    assert len(residues)==5 and sum(f[-4].degree()*f[-3] for f in residues)==18
    C0=products(M,Gu,Sn)
    d2,d1,d0,l0,l1,B0,K0,Qh,*_=gauge()
    for p,u0,K,FP,G,T,Z,fp,e0,e1,e2 in residues:
        fz=frame(p,u0,G,T,Z,K,FP);X=FP.gen()
        rows=[[fz(f)[0] for f in row] for row in M]
        full=rank(rows,K,3)
        xx=1-G;cc=xx-K(u0)*G;k=K(1+2*u0-u0*u0)
        p_ell=fz(ev(L4,s)); LL=fz(l0)[0]+fz(l1)[0]/G*X
        lx,l_c=[evalp(LL,a,K) for a in (xx,cc)]
        bx,b_c=[evalp(fz(B0),a,K) for a in (xx,cc)]
        ex,e_c=[evalp(p_ell,a,K) for a in (xx,cc)]
        XS=[(ij,n) for ij,(row,n) in C0.items() if any(fz(v)[0]!=0 for v in row)]
        print('Dh residue',fp,'theta,z',(T,Z),'mult',(e0,e1,e2),'rank',full,'divided nonzero',XS,
              'tail polynomial units',[x!=0 for x in (bx,b_c,ex,e_c,lx,l_c)],
              'z0 first/c expected',Z*ex==G*lx,2*Z*e_c==k*G*l_c,flush=True)
    return C0

def evalp(P,x,K):
    out=K(0)
    for c in reversed(P.coeffs()):out=out*x+c
    return out

if __name__=='__main__':
    audit(*data_for())
