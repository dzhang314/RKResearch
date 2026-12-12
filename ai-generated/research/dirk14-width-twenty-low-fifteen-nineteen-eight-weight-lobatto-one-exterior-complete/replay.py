#!/usr/bin/env python3
"""Exact interior Lobatto roles, with independent Macaulay replay."""
from functools import reduce
from itertools import combinations, permutations
from math import comb, isqrt
import sys

from sympy import GF
from sympy.polys.groebnertools import groebner
from sympy.polys.rings import ring


def degree(f):
    return max((sum(m) for m in f), default=-1)


def det(rows):
    if len(rows) == 1:
        return rows[0][0]
    return sum((-1)**j*b*det([r[:j]+r[j+1:] for r in rows[1:]])
               for j,b in enumerate(rows[0]) if b)


def dot(a,b):
    return sum(x*y for x,y in zip(a,b))


def cross(a,b):
    return [a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0]]


def verify(p,direct):
    assert p>13 and all(p%i for i in range(2,isqrt(p)+1))
    if direct:
        from flint import nmod_mat
    champ=GF(p)
    S,z=ring("z",champ)
    R,x,y=ring("x,y",champ,order="grevlex")

    def inv(a):
        return pow(int(a)%p,-1,p)

    def scale(f,b):
        return [a*b%p for a in f]

    def mul(a,b):
        c=[0]*(len(a)+len(b)-1)
        for i,r in enumerate(a):
            for j,s in enumerate(b):
                c[i+j]+=r*s
        return [v%p for v in c]

    def prod(f):
        return reduce(mul,f,[1])

    def val(f,r):
        return reduce(lambda u,a:(u*r+a)%p,reversed(f),0)

    def J(f,r):
        if direct:
            return r*val([a*inv(j+1)%p for j,a in enumerate(f)],r)%p
        return sum(a*pow(r,j+1,p)*inv(j+1) for j,a in enumerate(f))%p

    def dif(f):
        return [j*a%p for j,a in enumerate(f) if j]

    def solve(rows,rhs):
        A=[[x%p for x in r]+[y%p] for r,y in zip(rows,rhs)]
        for j in range(len(A)):
            i=next(i for i in range(j,len(A)) if A[i][j])
            A[i],A[j]=A[j],A[i]
            A[j]=scale(A[j],inv(A[j][j]))
            for i in range(len(A)):
                if i!=j:
                    A[i]=[(a-A[i][j]*b)%p for a,b in zip(A[i],A[j])]
        return [r[-1] for r in A]

    def card(r,nodes):
        f=prod([[-s,1] for s in nodes if s!=r])
        return scale(f,inv(val(f,r)))

    def bases(first):
        if direct:
            f,m=[],[]
            for r in first:
                l=card(r,(0,*first)); l2=mul(l,l)
                q=2*val(dif(l),r)
                f.append(dif(mul([1+r*q,-q],l2)))
                m.append(dif(mul([r,-1],l2)))
        else:
            g=prod([[0,1]]+[[-r,1] for r in first])
            A=[[J([0]*k+g,r) for k in range(3)] for r in first]
            f=[mul(g,solve(A,[int(i==j) for j in range(3)])) for i in range(3)]
            A=[[pow(r,k,p) for k in range(1,7)] for r in first]
            A += [[pow(r,k+1,p)*inv(k+1) for k in range(1,7)] for r in first]
            m=[[0]+solve(A,[-int(i==j) for j in range(6)]) for i in range(3)]
        for i,(u,w) in enumerate(zip(f,m)):
            assert u[0]==w[0]==0
            for j,r in enumerate(first):
                assert val(u,r)==J(w,r)==0 and J(u,r)==int(i==j)
                assert val(w,r)==(-int(i==j))%p
        return f,m

    def univariate(g,extra):
        n=degree(g)
        if n==0:return True
        assert n>0
        if not direct:
            for f in extra:g=g.gcd(f)
            return degree(g)==0
        cols=[(z**i*f)%g for f in extra for i in range(n)]
        A=[[int(col.get((i,),0)) for col in cols] for i in range(n)]
        return nmod_mat(A,p).rank()==n

    def monomials(d):
        return [(i,n-i) for n in range(d,-1,-1) for i in range(n,-1,-1)]

    class Space:
        """Polynomial residues and unit certificates in a necessary fifth ideal."""
        cap=18

        def __init__(self,fs):
            if not direct:
                self.gb=groebner(fs,R,method="buchberger")
                return
            self.cols=monomials(self.cap)
            self.index={k:i for i,k in enumerate(self.cols)}
            rows=[self.row(f,shift) for f in fs if f for shift in monomials(self.cap-degree(f))]
            A,rank=nmod_mat(rows,p).rref()
            self.pivots={}
            for i in range(rank):
                d={m:int(A[i,j]) for j,m in enumerate(self.cols) if A[i,j]}
                self.pivots[next(iter(d))]=R.from_dict(d)
            self.free=[m for m in self.cols if m not in self.pivots]

        def row(self,f,shift):
            row=[0]*len(self.cols)
            for (i,j),v in f.items():
                row[self.index[(i+shift[0],j+shift[1])]]=int(v)
            return row

        def rem(self,f):
            f=R(f)
            if not direct:return f.rem(self.gb)
            assert degree(f)<=self.cap
            return f-sum(c*self.pivots[m] for m,c in f.items() if m in self.pivots)

        def unit(self,extra):
            if not direct:return groebner([*self.gb,*extra],R,method="buchberger")==[R.one]
            if not self.rem(R.one):return True
            basis=[self.rem(f) for f in extra if f]
            old_rank=-1
            while basis:
                rows=[[int(f.get(m,0)) for m in self.free] for f in basis]
                M,rank=nmod_mat(rows,p).rref()
                if rank and M[rank-1,len(self.free)-1]==1 and all(not M[rank-1,i] for i in range(len(self.free)-1)):
                    return True
                if rank==old_rank:return False
                old_rank=rank
                basis=[R.from_dict({m:int(M[i,j]) for j,m in enumerate(self.free) if M[i,j]})
                       for i in range(rank)]
                basis=[*basis,*(self.rem(f*g) for f in basis for g in (x,y))]
            return False


    def scalar(h,clocks,values,v):
        rows=[[a,a*r,a*r*r,v[r],b] for a,r,b in zip(h,clocks[:4],values[:4])]
        r=clocks[-1]
        return (det(rows+[[1,r,r*r,0,0]]),
                det(rows+[[0,0,0,v[r],values[-1]]]))

    def mark_mats(clocks):
        cards=[card(r,(0,*clocks)) for r in clocks]
        return [[[J([0]*k+u,r) for u in cards] for r in clocks] for k in (0,1)]

    def qcoeff(h,clocks,mat,where,v,rem=lambda x:x):
        vals=[]
        for w in (0,1,-1):
            hh=h+[w]
            rows=[[hh[i],hh[i]*clocks[i],hh[i]*clocks[i]**2,
                   v[clocks[i]],rem(-dot(mat[i],hh))] for i in where]
            vals.append(rem(det(rows)))
        return [vals[0], rem((vals[1]-vals[2])*inv(2)),
                rem((vals[1]+vals[2])*inv(2)-vals[0])]

    def eliminate(T,B,coeff):
        A,C,D=coeff
        return A*T*T-C*T*B+D*B*B

    def fifth_marking(h,clocks,Jp,mat,v):
        T,B=scalar(h,clocks,Jp,v)
        M,N=[eliminate(T,B,qcoeff(h,clocks,j,range(5),v)) for j in mat]
        return T,B,M,N

    def completion_minors(h,clocks,Jp,v,r,T,B):
        ans=[]
        for sub in combinations(range(5),4):
            vals=[]
            for w in (0,1):
                hh=h+[w]
                vals.append(det([[hh[i]*(clocks[i]-r),hh[i]*clocks[i]*(clocks[i]-r),
                                  v[clocks[i]],Jp[i]] for i in sub]))
            ans.append((vals[1]-vals[0])*B-vals[0]*T)
        return ans

    leg=[(-1)**(7+j)*comb(7,j)*comb(7+j,j) for j in range(8)]
    hull=prod([[-1,1],dif(leg)])
    roots=tuple(r for r in range(p) if val(hull,r)==0)
    assert len(roots)==7 and 0 not in roots and 1 in roots and hull[-1]%p
    assert scale(hull,inv(hull[-1]))==prod([[-r,1] for r in roots])
    inside=tuple(r for r in roots if r!=1)
    v={r:r*inv(J([0]+prod([[-s,1] for s in roots if s!=r]),1))%p for r in roots}

    early_count=early_fourth=early_fifth=0
    for a,t,u in permutations(inside,3):
        V=prod([[0,1],[-a,1],[-t,1],[-u,1]])
        l=[J([0]*k+V,t) for k in range(3)]
        assert l[0]
        phi=mul(V,[-l[1],l[0]])
        psi=mul(V,[-l[2],0,l[0]])
        assert J(phi,t)==J(psi,t)==0
        _,m=bases((a,t,u))
        early_count+=1
        for d in inside:
            if d in (a,t,u):continue
            U=lambda r:((u-r)*z*J(phi,a)+(r-a)*J(phi,u))*inv(u-a)
            W=lambda r:((u-r)*z*J(psi,a)+(r-a)*J(psi,u))*inv(u-a)
            F,G=val(phi,d),val(psi,d)
            A,B=J(phi,d),J(psi,d)
            N=(F*B-G*A)%p
            assert F and N
            cut=lambda r:F*W(r)-G*U(r)
            D=cut(d)
            X=A*W(d)-B*U(d)
            Y=(val(m[0],d)+z*val(m[2],d))*D+z*N
            Q=X*Y-(J(m[0],d)+z*J(m[2],d))*D*D
            assert degree(Q)==3 and univariate(Q,[z*D])
            for r in (0,a,t,u):
                assert univariate(Q,[cut(r)]),(p,(a,t,u,d),r,"early completion")
            early_fourth+=1
            for e in inside:
                if e in (a,t,u,d):continue
                clocks=(a,t,u,d,e)
                Jp=[J(prod([[0,1]]+[[-s,1] for s in clocks]),r) for r in clocks]
                _,_,M,Nm=fifth_marking([D,S.zero,z*D,z*N],clocks,Jp,mark_mats(clocks),v)
                assert univariate(Q,[M,Nm]),(p,clocks,"early")
                early_fifth+=1
    assert (early_count,early_fourth,early_fifth)==(120,360,720)

    all_first=all_fourth=all_fifth=0
    for first in combinations(inside,3):
        f,m=bases(first)
        all_first+=1
        for d in inside:
            if d in first:continue
            chi=[r-d for r in first]
            Frow=[val(u,d) for u in f]; Arow=[J(u,d) for u in f]
            Lrow=[a*b%p for a,b in zip(chi,Frow)]
            Irow=[a*b%p for a,b in zip(chi,Arow)]
            Prow=[val(u,d) for u in m]; Jrow=[J(u,d) for u in m]
            pole=[a%p for a in cross(Frow,Lrow)]
            singular=[a%p for a in cross(Lrow,Irow)]
            assert any(pole) and all(singular)
            hp=-dot(pole,Prow)%p
            singular=[a*inv(singular[0])%p for a in singular]
            Fs,As=dot(singular,Frow),dot(singular,Arow)
            Qs=(As-z)*(dot(singular,Prow)+z)-dot(singular,Jrow)*Fs
            assert degree(Qs)==2
            k=next(k for k,r in enumerate(Lrow) if r)
            i,j=[r for r in range(3) if r!=k]

            def plane(R,a,b):
                h=[0,0,0]
                h[i],h[j]=a,b
                h[k]=(1-Lrow[i]*a-Lrow[j]*b)*inv(Lrow[k])
                return [R(r) for r in h]

            def fourth(h):
                F,I=dot(h,Frow),dot(h,Irow)
                H=dot(h,Arow)-I*F
                Y=dot(h,Prow)+H
                return F,H,Y,I*Y-dot(h,Jrow)

            all_fourth+=1
            for e in inside:
                if e in (*first,d):continue
                clocks=(*first,d,e)
                Jp=[J(prod([[0,1]]+[[-s,1] for s in clocks]),r) for r in clocks]
                mm=mark_mats(clocks)
                _,_,Mp,Np=fifth_marking(pole+[hp],clocks,Jp,mm,v)
                assert Mp%p or Np%p
                for r in (0,*first,d):
                    assert (Np-r*Mp)%p,(p,clocks,r,"pole")
                _,_,Ms,Ns=fifth_marking(singular+[z],clocks,Jp,mm,v)
                assert univariate(Qs,[Ms,Ns]),(p,clocks,"singular")
                for r in ((d,) if Fs%p else (0,*first,d)):
                    assert univariate(Qs,[Ns-r*Ms]),(p,clocks,r,"singular completion")

                for r in (0,*first):
                    a=(Frow[i]-Frow[k]*Lrow[i]*inv(Lrow[k]))%p
                    b=(Frow[j]-Frow[k]*Lrow[j]*inv(Lrow[k]))%p
                    target=inv(r-d)-Frow[k]*inv(Lrow[k])
                    assert a or b
                    h=plane(S,z,(target-a*z)*inv(b)) if b else plane(S,target*inv(a),z)
                    F,H,_,Q=fourth(h)
                    assert F==inv(r-d) and degree(H)<=1 and degree(Q)<=2
                    T,B,M,N=fifth_marking(h+[H],clocks,Jp,mm,v)
                    assert univariate(Q,[N-r*M,*completion_minors(h+[H],clocks,Jp,v,r,T,B)]),(p,clocks,r,"fifth completion")

                h=plane(R,x,y)
                F,H,Y,Q=fourth(h)
                T,B,M,N=fifth_marking(h+[H],clocks,Jp,mm,v)
                fe,je=[val(u,e) for u in f],[J(u,e) for u in f]
                ce,jce=dot(h,[a*b for a,b in zip(chi,fe)]),dot(h,[a*b for a,b in zip(chi,je)])
                X,JX=dot(h,fe)-F*ce,dot(h,je)-F*jce
                U,JU=dot(h,[val(u,e) for u in m])-Y*ce,dot(h,[J(u,e) for u in m])-Y*jce
                W=1-F*(e-d)
                E=eliminate(T,B,[JX*U-X*JU,JX-W*U-X*Y*(e-d),-W])
                assert degree(Q)<=3 and all(degree(q)<=12 for q in (M,N,E))
                space=Space([Q,M,N,E])
                assert space.unit([T]),(p,clocks,"nonunit T")
                for r in (0,*clocks):
                    assert space.unit(completion_minors(h+[H],clocks,Jp,v,r,T,B)),(p,clocks,r,"sixth completion")

                last=next(r for r in inside if r not in clocks)
                long=clocks+(last,)
                h5=[space.rem(T*w) for w in h+[H]]+[space.rem(-B)]
                quads=[]
                for sub in combinations(range(5),4):
                    for s in mark_mats(long):
                        quads.append(qcoeff(h5,long,s,sub+(5,),v,space.rem)[::-1])
                results=[]
                for a,b in combinations(quads,2):
                    res=space.rem(det([a+[0],[0]+a,b+[0],[0]+b]))
                    if res and degree(res)==0:
                        results=[res]
                        break
                    if res and res not in results:
                        results.append(res)
                assert space.unit(results),(p,clocks,"sixth resultants")
                all_fifth+=1
    assert (all_first,all_fourth,all_fifth)==(20,60,120)
    print(f"{p}: nonzero Lobatto nodes {','.join(map(str,roots))}.")
    print("Early-dead: 120 triples, 360 fourth cubics/1440 completion guards, 720 fifth roles.")
    print("All-live: 20 triples, 60 fourth roles, 120 pole/singular roles, "
          "480 fifth completion guards, 720 pre-sixth completion guards, 120 sixth roles.")


if __name__=="__main__":
    assert sys.argv[1:] in ([],["direct"])
    for p in (3203,4253):
        verify(p,bool(sys.argv[1:]))
