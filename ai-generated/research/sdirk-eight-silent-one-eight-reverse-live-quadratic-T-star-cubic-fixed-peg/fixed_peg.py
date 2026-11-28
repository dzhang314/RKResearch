"""Reciprocal-ratio and fixed-ordinary-peg rank audit at all prior H_* drops."""
from pathlib import Path
import sys

sibling = (Path(__file__).resolve().parent.parent /
           "sdirk-eight-silent-one-eight-reverse-live-quadratic-T-star-cubic-symmetric-finite")
if sibling.is_dir():
    sys.path.insert(0, str(sibling))

from sixth_local import *
from collections import Counter

def evalp(F,x,K):
    v=K(0)
    for a in reversed(F.coeffs()):v=v*x+a
    return v

def rank_profile(rows,K,width):
    A=[];columns=[];piv=[]
    for i,f in enumerate(rows):
        a=f[:]
        for b,j in zip(A,columns):
            q=a[j]
            a=[x-q*y for x,y in zip(a,b)]
        j=next((j for j in range(width) if a[j]!=0),None)
        if j is not None:
            ze=a[j]
            A.append([x/ze for x in a]);columns.append(j);piv.append(i)
    return len(piv),tuple(piv)

def fixed(K,P,p,u0,G,theta,fz):
    d2,d1,d0,L0,L1,B0,K0,Qh,*_=gauge()
    X=P.gen();L4p=fz(ev(L4,s));L3p=fz(ev(L3,s))
    B=fz(B0);Kp=fz(K0);Qp=fz(Qh)
    assert B.degree()==Qp.degree()==2
    x=K(1)-G;c=x-G*K(u0);k=K(1+2*u0-u0*u0)
    ep=lambda F,y:evalp(F,y,K)
    Bx,Bc=ep(B,x),ep(B,c)
    # Source and residue: true fixed peg differences and actual k are units.
    assert G!=0 and k!=0 and c!=x and Bx!=0 and Bc!=0
    DR=k*Bx*Bc*(c-x)
    assert DR!=0
    mat=[[] for _ in range(7)]
    for j,S in enumerate((X*L4p,-L4p,L3p,P(0))):
        nu=K(int(j==3))
        U=(2*(X-3*G)*S)%B
        V=U+nu*B
        R0=(-4*(X-3*G)**2*S*L4p)%B
        # This is the point lambda=0 of the genuine integral rows.
        lam=K(0)
        P0=lam*R0
        Pa=DR*P0+B*(k*Bc*(c-X)*(-ep(V,x)*ep(L4p,x)-ep(P0,x))
                    +Bx*(X-x)*(-2*ep(V,c)*ep(L4p,c)-k*ep(P0,c)))
        h=(Kp*V-8*G**4*S)%Qp
        jrow=S*L4p.derivative()-S.derivative()*L4p
        w=(Kp*Pa+8*G**4*DR*lam*V*L4p)%Qp
        dd=(4*DR*(ep(jrow,c)-ep(jrow,x))
            +4*DR*lam*(k*ep(V.derivative(),c)*ep(L4p,c)-2*ep(V.derivative(),x)*ep(L4p,x))
            +lam*(k*k*ep(Pa.derivative(),c)-4*ep(Pa.derivative(),x)))
        # Fixed-peg transport uses no division at the cubic-head zeros.
        assert ep(Pa,x)==-DR*ep(V,x)*ep(L4p,x)
        assert k*ep(Pa,c)==-2*DR*ep(V,c)*ep(L4p,c)
        for row,v in zip(mat,(ep(S,x)-lam*ep(V,x),2*ep(S,c)-k*lam*ep(V,c),h[0],h[1],dd,w[0],w[1])):
            row.append(v)
    prof=tuple(rank_profile(mat[:i],K,4) for i in (4,5,7))
    return prof,mat


def determinant(A,K):
    assert len(A)==len(A[0])
    if len(A)==1:return A[0][0]
    return sum(((-1)**j * a * determinant([[row[i] for i in range(len(A)) if i!=j] for row in A[1:]],K)
                for j,a in enumerate(A[0])),K(0))

def reciprocal_shape(K,P,p,u0,G,theta,fz):
    # Evaluate the original S=lambda*SSharp normalization at lambda=0.
    d2,d1,d0,L0,L1,B0,K0,Qh,*_=gauge()
    X=P.gen();L4p=fz(ev(L4,s));L3p=fz(ev(L3,s))
    B=fz(B0);Kp=fz(K0);Qp=fz(Qh)
    assert B.degree()==Qp.degree()==2
    x=K(1)-G;c=x-G*K(u0);k=K(1+2*u0-u0*u0)
    ep=lambda F,y:evalp(F,y,K)
    Bx,Bc=ep(B,x),ep(B,c)
    DR=k*Bx*Bc*(c-x)
    assert G!=0 and DR!=0
    mat=[[] for _ in range(5)];data=[]
    for j,S in enumerate((X*L4p,-L4p,L3p,P(0))):
        nu=K(int(j==3))
        U=(2*(X-3*G)*S)%B
        R0=(-4*(X-3*G)**2*S*L4p)%B
        lam=K(0)
        V=lam*U+nu*B
        P0=lam*lam*R0
        Pa=DR*P0+B*(k*Bc*(c-X)*(-ep(V,x)*ep(L4p,x)-ep(P0,x))
                    +Bx*(X-x)*(-2*ep(V,c)*ep(L4p,c)-k*ep(P0,c)))
        h=(Kp*V-8*G**4*lam*S)%Qp
        jrow=S*L4p.derivative()-S.derivative()*L4p
        dd=(4*DR*(ep(jrow,c)-ep(jrow,x))
            +4*DR*(k*ep(V.derivative(),c)*ep(L4p,c)-2*ep(V.derivative(),x)*ep(L4p,x))
            +k*k*ep(Pa.derivative(),c)-4*ep(Pa.derivative(),x))
        for row,v in zip(mat,(ep(S,x)-ep(V,x),2*ep(S,c)-k*ep(V,c),h[0],h[1],dd)):
            row.append(v)
        data.append((S,V,Pa))
    r,rows=rank_profile(mat,K,4)
    if r==4:return ('excluded by reciprocal normalized linear rank',r)
    if r!=3:return ('unresolved normalized rank',r)
    A=[mat[i] for i in rows]
    w=[(-1)**j*determinant([[row[i] for i in range(4) if i!=j] for row in A],K) for j in range(4)]
    assert any(a!=0 for a in w)
    assert all(sum((a*b for a,b in zip(w,row)),K(0))==0 for row in mat)
    S,V,Pa=[sum((a*b[k] for a,b in zip(w,data)),P(0)) for k in range(3)]
    D=DR*V*V*L4p+S*Pa
    d,rest=divmod(D,B);assert not rest
    # This divides B only as an actual polynomial factor, not its residue value.
    if d%Qp:
        return ('excluded by normalized fixed-peg middle nodal remainder',r)
    do,rest=divmod(d,(X-x)*(X-c))
    assert not rest
    return ('unresolved normalized monic degree',do.degree())

def audit(P,Gu,Sn,F,GG,p,u0):
    weight=0;st=Counter(); ms=[]
    for fp,e0 in GG.factor()[1]:
        K=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)(list(map(int,fp.coeffs()))),var='G')
        FP=fq_default_poly_ctx(K);G=K.gen()
        fz=frame(p,u0,G,K(0),K(0),K,FP)
        fs=[fz(v,0) for v in P.values()]
        assert any(f.degree()==q.degrees()[0] for f,q in zip(fs,P.values()))
        Q=foldmax(FP,fs); modes=Q.factor()[1]
        assert len(modes)==1 and modes[0][0].degree()==1
        for th,i in modes:
            theta=zroot(th)
            fz=frame(p,u0,G,theta,K(0),K,FP)
            rs=[fz(fi,3) for fi in F.values()]
            anylead=any(f.degree()==q.degrees()[3] for f,q in zip(rs,F.values()))
            if anylead:continue
            assert foldmax(FP,rs)==1
            assert fz(Gu[Sn.index('H_at_s_y')])[0]==0
            re,mat=fixed(K,FP,p,u0,G,theta,fz)
            print('literal H loss',fp.degree(),fp,'theta mult',i,'gamma mult',e0,
                  'rank heads/tail, +derivative, +fixed signed',re,flush=True)
            lead=tuple(a[0] for a in re)
            if re[-1][0]<4:
                rf=reciprocal_shape(K,FP,p,u0,G,theta,fz)
                print('reciprocal shape normalization',fp.degree(),fp,rf,flush=True)
            else:
                rf=('excluded by reciprocal terminal derivative rank',re[-1][0])
            st[(lead,rf)]+=1;weight+=e0*fp.degree()
            ms.append((fp,theta,re,mat))
    assert sum(st.values())==12 and weight==135
    assert st=={
        ((3,4,4),('excluded by reciprocal terminal derivative rank',4)):8,
        ((3,3,3),('excluded by normalized fixed-peg middle nodal remainder',3)):4,
    }
    print('full H-loss census',dict(st),'weighted diagonal coverage',weight,flush=True)
    return ms
if __name__=='__main__':
    P,Gu,Sn,F,M,D=prim()
    p,u0=977,754
    q3=fmpq_poly([2,-1,-4,1])
    assert q3.factor()[1]==[(q3,1)] and fmpz(p).is_prime()
    assert (u0**3-4*u0*u0-u0+2)%p==0 and (3*u0*u0-8*u0-1)%p!=0
    ordg_bound(P[(1,2,3)],P[(1,2,4)],112)
    res=preliminary(P,Gu,Sn,p,u0)
    assert res.degree()==240
    for I in combinations(range(len(M)),3):
        if I not in F:
            q=minor(M,I)
            if q:F[I]=defl(q,Gu)[0]
    audit(P,Gu,Sn,F,res,p,u0)
