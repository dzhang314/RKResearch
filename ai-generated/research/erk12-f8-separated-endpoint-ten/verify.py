"""Rational exploration: actual separated F8 endpoint, signed reverse folds."""
import os
import runpy
from hashlib import sha256
from pathlib import Path
from fractions import Fraction as Q
from itertools import combinations
from math import prod
from functools import lru_cache
from flint import fmpq_mat

R=Path(os.environ.get('RK_RESEARCH_DIR',Path(__file__).resolve().parent.parent))
Z=Q(0); O=Q(1)
dot=lambda v,w:sum((a*b for a,b in zip(v,w)),Z)

def add(p,q):
    h=[Z]*max(len(p),len(q))
    for i,t in enumerate(p):h[i]+=t
    for i,t in enumerate(q):h[i]+=t
    return h

def scalar(p,u):return [u*v for v in p]
def times(p,q):
    h=[Z]*(len(p)+len(q)-1)
    for i,a in enumerate(p):
        for j,b in enumerate(q):h[i+j]+=a*b
    return h

def ev(p,x):
    y=Z
    for t in p[::-1]:y=y*x+t
    return y

def I(p,x=O):return sum((t*x**(i+1)/(i+1)for i,t in enumerate(p)),Z)
def nodal(U):
    p=[O]
    for u in U:p=times(p,[-u,O])
    return p

def cardinal(U):
    r=[]
    for i,u in enumerate(U):
        p=nodal(U[:i]+U[i+1:]);r.append(scalar(p,O/ev(p,u)))
    return r

def interp(U,v):
    out=[Z]*len(U)
    for p,u in zip(cardinal(U),v):out=add(out,scalar(p,u))
    return out

def matrix(rows):return fmpq_mat([[str(a) for a in row] for row in rows])
def rank(rows):return matrix(rows).rank()

def solve(rows,right):
    n=len(rows);M=matrix(rows)
    out=M.solve(matrix([[v] for v in right]))
    return [Q(str(out[i,0])) for i in range(n)]

def inverse_columns(rows):
    n=len(rows); M=matrix(rows).inv()
    return [[Q(str(M[i,j]))for j in range(n)]for i in range(n)]

def forward(A=Q(1,4),B=Q(3,7),Theta=Q(2)):
    source=R/'erk-dense-five-four-dirty-contact'/'build.py'
    assert sha256(source.read_bytes()).hexdigest()=='1abf52ccc0333d39e9a5491a28157c33a05fa694931cc048e1482a47677462e1'
    h=runpy.run_path(str(source))['xy'](A,Theta,None,b_fixed=B,prefix=True)
    L,c,d,y=h['L'],h['c'],h['d'],h['y']
    assert y==Q(3,2) and len({Z,O,y,Theta})==4
    P=nodal([Z,O,y,Q(1,2)])
    J=[dot(row,[u*u*v for u,v in zip(c,d)])for row in L]
    res=[dot(row,[u**4 for u in c])-x**5/5 for row,x in zip(L,c)]
    mu=res[4]/J[4]
    eta=(2*A-1)/A
    Delta=6*A*B-4*A-4*B+3
    assert mu+eta==-1/(5*A*(2*B-1))
    assert all(ev(P,u)+eta*(u-1)*(u-y)*v==0 for u,v in zip(c,d))
    Jt=-I(P,Theta)/(eta+mu)
    inp=[[u**j for u in c]for j in range(4)]+[d,[u*v for u,v in zip(c,d)],[u*u*v for u,v in zip(c,d)]]
    target=[Theta**(j+1)/(j+1)for j in range(4)]+[Z,Z,Jt]
    row=solve(inp,target)
    assert [dot(row,p)for p in inp]==target
    Rt=dot(row,[u**4 for u in c])-Theta**5/5
    assert Rt==mu*Jt and Jt/J[4]==-120*I(P,Theta) and Jt
    assert J[6]/J[4]==y**3*(6*y*y-15*y+10)
    L=L+[row];c=c+[Theta];d=d+[Z]
    U=[[x**j for j in range(5)]+[w*x**j for j in range(3)]for x,w in zip(c,d)]
    U0=inverse_columns(U)
    D=[[U0[j][i]*Theta**j for i in range(8)]for j in range(5)]
    F=[[v/Theta for v in out]for out in L]
    assert [sum(col,Z) for col in zip(*D)]==[Z]*7+[O]
    assert D[0]==[O]+[Z]*7
    Iv=[sum((v/(j+1)for j,v in enumerate(col)),Z)for col in zip(*D)]
    assert Iv!=F[-1]+[Z]
    assert [dot(D[j],[O]*8)for j in range(5)]==[O]+[Z]*4
    print('actual F8 nonliteral row: y, theta, mu, Jtheta/Jone',y,Theta,mu,Jt/J[4])
    return F,D,y/Theta,O/Theta,J[6]/J[4],Jt/J[4]

def scalar_mesh():
    # One extra K moment beyond cardinal degree-ten: choose eighth of nine by exact quotient.
    T=list(map(Q,['1/2','81/125','783/1000','33/1000','27/250','223/250']))
    a=Q(1,3);U=T+[Q(2,9),a]
    P=nodal([Z,O]+U)
    assert I(P)
    z=I([Z]+P)/I(P)
    T=T+[z,Q(2,9),a]
    sites=[Z]+T+[O]
    assert len(set(sites))==11 and all(Z<x<O for x in T)
    masses=[I(p)for p in cardinal(sites)]
    assert all(masses) and [sum((w*x**j for w,x in zip(masses,sites)),Z)for j in range(12)]==[O/(j+1)for j in range(12)]
    K=[Z,-O,O]
    g=[I(times(K,nodal(T[:i]+T[i+1:])))for i in range(9)]
    ga=g[-1];gam=[v/ga for v in g];Y=[v/a for v in T]
    assert all(g) and gam[-1]==1
    print('actual 11 scalar weights, degree 11 exact, gap/abs(mu) bounded',min(abs(x-y)for x,y in combinations(sites,2)),min(map(abs,masses)))
    return a,Y,masses,gam

def backward():
    a,Y,masses,g=scalar_mesh()
    # Raw old +0,+a,-0,-a; then genuinely separate mute scalar 0, nine nonendpoints, 1.
    L=[[],[O], [Z,Z],[O,Z,Z], [Z]*4]
    cyc=[Z,O,Z,O,Z]; weights=[O,O,-O,-O,masses[0]]
    fs=[]; ff=[]; ff2=[];d0=-O/2
    ell=(4*Y[0]-6)/3
    for i,t in enumerate(Y):
        # Local d=L Y-Y^2/2 is zero, e=L Y^2-Y^3/3 equals ell*f, f=L d.
        if i==0: coeff=[t*t/2]
        elif i==1:
            s=Y[0]
            coeff=solve([[O,s],[O+ell/2,s*s]],[t*t/2,t**3/3])
            pol=interp(Y[:2],[g[j]*q/Y[j]for j,q in enumerate(fs+[-coeff[0]/2])])
        elif i<4:
            f=t*ev(pol,t)/g[i];old=-2*f
            vs=solve([Y[:2],[u*u for u in Y[:2]]],[t*t/2-old,t**3/3+ell*f-old])
            coeff=[old]+vs+[Z]*(i-2)
        else:
            f=t*ev(pol,t)/g[i]
            target=[t*t/2,t**3/3+ell*f,t**4/4+t*ev(p4,t)/g[i],f,t*ev(pl,t)/g[i]]
            coeff=solve(F,target)+[Z]*(i-4)
        old,*scoef=coeff
        row=[t-sum(coeff,Z),old,Z,Z,Z]+scoef
        assert len(row)==len(L)
        f=old*d0
        dt=dot(row,cyc)-t*t/2
        et=dot(row,[u*u for u in cyc])-t**3/3
        ft=dot(row,[u**3 for u in cyc])-t**4/4
        lt=dot(row,[Z]*5+fs)
        assert dt==0 and et==ell*f
        if i>0:assert g[i]*f/t==ev(pol,t)
        fs.append(f);ff.append(ft);ff2.append(lt)
        L.append(row);cyc.append(t);weights.append(masses[i+1])
        if i==3:
            p4=interp(Y[:4],[g[j]*q/Y[j]for j,q in enumerate(ff)])
            pl=interp(Y[:4],[g[j]*q/Y[j]for j,q in enumerate(ff2)])
            ds=[O]+Y[:4]
            F=[[u**j for u in ds]for j in (1,2,3)]+[[d0]+[Z]*4,[Z]+fs[:4]]
            assert rank(F)==5
    L.append([O/a]+[Z]*(len(L)-1));cyc.append(O/a);weights.append(masses[-1])
    assert all(dot(r,[O]*len(r))==t for r,t in zip(L,cyc))
    assert all(all(not r[j]for j in (2,3,4,13,14)if j<len(r))for r in L)
    # The 31 nonconstant reverse words through four, at the literal old/scalar rows.
    D0={():([O]*len(L),[O])}
    def rec(k,vec,pol):
        if k==4:return 0
        n=0
        for unary in (0,1):
            if unary:
                nxt=[dot(r,vec)for r in L]
                nom=[Z]+[u/(j+1)for j,u in enumerate(pol)]
            else:
                nxt=[x*y for x,y in zip(vec,cyc)]
                nom=[Z]+pol
            assert nxt[2]==nxt[0] and nxt[3]==nxt[1] and nxt[4]==0
            if k<1:assert [ev(nom,t)for t in cyc]==nxt
            else:
                xx=[g[i]*(nxt[5+i]-ev(nom,t))/t for i,t in enumerate(Y)]
                f=interp(Y[:k+1],xx[:k+1])
                assert [ev(f,t)for t in Y]==xx
                if k==1:assert not any(xx)
            n+=1+rec(k+1,nxt,nom)
        return n
    assert rec(0,*D0[()])==30
    print('actual 31 reverse words through four including constant; quadratic honest, real five-feature solve')
    return a,L,cyc,weights

def assemble(F,D,a,L,Y,masses):
    n=len(L); X=[O-a*y for y in Y]; ix=lambda i:8+n-1-i
    A=[list(r)for r in F]; b=[Z]*8;c=[sum(r,Z)for r in F]
    # scalar T=1 fuses with F origin; old negatives fuse with silent actual mates.
    folds={ix(14):0,ix(3):ix(13),ix(2):ix(4)}
    slot=dict(enumerate(range(8)))
    for i in range(n-1,-1,-1):
        p=ix(i)
        prs=list(range(n-1,i,-1)); t=[a*masses[j]*L[j][i]/masses[i] for j in prs]
        full=[I(col,X[i])-dot(t,[ev(col,X[j])for j in prs])for col in zip(*D)]+t
        assert len(full)==p
        row=[Z]*len(A)
        for j,v in enumerate(full):row[slot[j]]+=v
        if p in folds:
            k=slot[p]=slot[folds[p]]
            assert X[i]==c[k] and row==A[k]+[Z]*(len(row)-k)
            b[k]+=masses[i]
        else:
            slot[p]=len(A);A.append(row);b.append(masses[i]);c.append(X[i])
    assert list(map(len,A))==list(range(20))
    assert len({tuple(r+[Z]*(20-len(r)))for r in A})==20
    assert all(sum(r,Z)==v for r,v in zip(A,c))
    q=slot[ix(4)]
    assert q>7 and c[q]==c[7]==1 and b[q]!=0 and A[q]!=A[7]+[Z]*(q-7)
    assert A[:8]==F
    print('23 raw -> 20 strict distinct physical rows; 3 literal folds and genuinely separate primal 1')
    return A,b

@lru_cache(None)
def size(t):return 1+sum(map(size,t))
@lru_cache(None)
def gamma(t):return size(t)*prod(map(gamma,t))
@lru_cache(None)
def name(t):return '['+''.join(map(name,t))+']'
@lru_cache(None)
def graft(t):
    return frozenset([tuple(sorted(t+((),)))]+[tuple(sorted(t[:i]+(u,)+t[i+1:]))for i,v in enumerate(t)for u in graft(v)])

def all_grafts(n):
    T={()}
    for i in range(1,n+1):
        yield sorted(T)
        T={q for t in T for q in graft(t)}

def all_parts(n):
    W=[]
    for i in range(1,n+1):
        def rec(k,left,ls):
            if left==0:yield ls
            else:
                for j in range(k,len(W)):
                    t=W[j];s=size(t)
                    if s>left:break
                    yield from rec(j,left-s,ls+(t,))
        u=list(rec(0,i-1,()));yield u;W.extend(u)

def vectors(A):
    @lru_cache(None)
    def phi(t):
        p=[O]*len(A)
        for x in t:
            aphi=tuple(dot(r,phi(x))for r in A)
            p=[v*w for v,w in zip(p,aphi)]
        return tuple(p)
    return phi

def sources(F,D,U,V,omega,nu):
    phi=vectors(F); accum=[]; cnt=[]; leak=[]; raw=[]; all_ranks=[]
    for n,T in enumerate(all_grafts(10),1):
        L=[]
        for t in T:
            w=[-dot(d,phi(t))for d in D]
            if n<=5:
                w[n-1]+=Q(n,gamma(t));assert not any(w);raw.append(t)
            elif max(map(size,t),default=0)<=5:
                w=w+[Z]*(n-5)
                w[n-1]+=Q(n,gamma(t));assert not w[0]
                if n==6:
                    assert ev(w,U)==omega*ev(w,V) and ev(w,O)==nu*ev(w,V)
                    leak.append(ev(w,O))
                L.append(w+[Z]*(10-len(w)))
        if L:
            accum.extend(L);cnt.append(len(L)); all_ranks.append(rank(accum))
    assert len(raw)==17 and any(leak)
    print('true rooted sources: 17 low, eligible counts',cnt,'cumulative ranks',all_ranks)
    assert all_ranks[:3]==[3,5,7]
    return all_ranks

def audit(A, b, n=10):
    phi=vectors(A); counts=[0,0]
    for p,gen in enumerate((all_grafts,all_parts)):
        @lru_cache(None)
        def f(t,i):
            return prod((sum((a*f(u,j) for j,a in enumerate(A[i]) if a),Z) for u in t),start=O)
        for k,T in enumerate(gen(n+1),1):
            if k<=n:
                for t in T:
                    v=dot(b,phi(t))if p==0 else sum((w*f(t,i) for i,w in enumerate(b)if w),Z)
                    assert v==O/gamma(t),(name(t),k,v-O/gamma(t))
                counts[p]+=len(T)
            else:
                for t in T:
                    v=(dot(b,phi(t))if p==0 else sum((w*f(t,i) for i,w in enumerate(b)if w),Z))-O/gamma(t)
                    if v:
                        if p==0:d0,t0=v,t
                        elif t==t0:assert v==d0
                        if p==0:break
                if p:assert any(t==t0 for t in T)
    print('two literal exact through-%d original tree counts'%n,counts, 'next first original failure',name(t0))
    assert -Q(13,10**7)<d0<-Q(12,10**7)
    print('next exact rational residual',d0)
    assert counts==[1205]*2

def main():
    F,D,U,V,omega,nu=forward()
    sources(F,D,U,V,omega,nu)
    A,b=assemble(F,D,*backward())
    audit(A,b)

if __name__=='__main__':main()
