"""Exact nonzero-d pure-quartic-old ingress with zero after three."""
from fractions import Fraction as Fr
from itertools import combinations
from math import prod
from flint import arb, fmpq, fmpq_mat, fmpq_poly, ctx
from after3_util import *
ctx.prec=820
o,z=arb(1),arb(0)
def Q(n=0,d=1):
    c=Fr(n)/d
    return arb(fmpq(c.numerator,c.denominator))
def rat(n=0,d=1): return Fr(n)/d
def guard(u):assert 0 not in u,u
def live(q):assert q
def eq(u):
    assert 0 in u and abs(u)<Q('1e-90'),u
def raft(v):
    return fmpq_mat([[str(x)for x in row]for row in v])
def rat_solve(A,b):
    x=raft(A).solve(raft([[v]for v in b]))
    ans=[Fr(str(x[i,0]))for i in range(len(b))]
    assert [dot(a,ans,Fr(0))for a in A]==b
    return ans
def times_x(p):
    return [0]+p[:]
def rem(p,N):
    assert N[-1]==1
    while len(p)>=len(N):
        a=p[-1]
        i=len(p)-len(N)
        for k,v in enumerate(N):p[i+k]-=a*v
        assert not p.pop()
    return p

def seed(verbose=True):
    s,t,w,d=rat(1,6),rat(1,5),rat(1,4),rat(-1,6)
    ys=[s,t,w]
    a=s*s/2+d
    E=lambda y:2*d/3+(a-s**3/3-2*d/3)*(y-1)/(s-1)
    F=lambda y:-a*(y-1)/(2*(s-1))
    B=(d/s+rat(1,2))/(s-1); A=-rat(1,2)-B
    H=lambda y:A*y*y/2+B*y**3/3
    M=lambda y:F(y)-A*d-B*E(y)
    live(H(t));h=M(t)/H(t);live(h)
    assert h==rat(415,459)
    g=rat(604,765); live(g)
    def test(g,verbose=False):
        nodes=[rat(1),s,t,w]; pre=[-rat(1,2),d,d/h,d/g]
        p=linterp(nodes,[v/u for u,v in zip(nodes,pre)],rat,live)
        R=rem(times_x(p),nodal(nodes,rat))
        # Actual donor-coordinate relation Yd=Yq + beta*d.
        live(p[-1]);live(R[-1])
        beta=R[-1]/p[-1]
        q=[v-beta*u for v,u in zip(R,p)]
        assert q.pop()==0
        for y,v in zip(nodes,pre):assert y*v==y*ev(q,y,Fr(0))+beta*v
        U=lambda y:sum(x*y**(i+2)/(i+2)for i,x in enumerate(q))
        I=linterp(ys,[U(s),h*U(t),g*U(w)],rat,live)[0]
        if verbose:
            print('Exact t ratio',h,'w ratio',g,'actual d/Y and d cubic coefficients',p[-1],R[-1])
        return I
    assert test(g,verbose)==0
    # Actual first three chronological raw receiving rows.
    L=[[a]]
    C=[rat(1),s,t,w]
    D=[-rat(1,2),d,d/h,d/g]
    q=[rat(1),h,g]
    for i in (1,2):
        f=ys[i];rr=[C[:i+1],[x*x for x in C[:i+1]],D[:i+1]]
        pp=[f*f/2+d/q[i],f**3/3+E(f)/q[i],F(f)/q[i]]
        L.append(rat_solve(rr[:i+1],pp[:i+1]))
    Di=[x*v for x,v in zip(C,D)]
    for i,(y,p,a0) in enumerate(zip(ys,L,q)):
        assert a0*(dot(C,p,Fr(0))-y*y/2)==d
        assert a0*(dot([x*x for x in C],p,Fr(0))-y**3/3)==E(y)
        assert a0*dot(D,p,Fr(0))==F(y)
    G=linterp(ys,[v*(dot([x**3 for x in C],p,Fr(0))-y**4/4)for y,p,v in zip(ys,L,q)],rat,live)
    J=linterp(ys,[v*dot(Di,p,Fr(0))for p,v in zip(L,q)],rat,live)
    old_pure=-rat(1,4)+sum(G)/(2*d)
    # Scale by d: old Euler d=-1/2, so its correction is 1/(2d).
    live(old_pure)
    if verbose:print('True first pure-old quartic value',old_pure,'actual rank 4 predecessors, rank 5 including active origin')
    return ys,[rat(1),h,g],d,E,F,G,J,L,old_pure

def gram():
    ys,gs,*_=seed()
    a,eps=rat(4,5),rat(1,10000000)
    X=[a*x for x in ys]+[a]
    g=gs+[rat(1)]
    b=[v/prod(t-w for j,w in enumerate(X)if j!=i)for i,(t,v)in enumerate(zip(X,g))]
    m=[sum(v*u**j for v,u in zip(b,X))for j in range(5)]
    B=[[rat(1,i+j+3)-rat(1,i+j+2)for j in range(5)]for i in range(5)]
    assert raft(B).det()
    Q4=rat_solve(B,m)
    J5=[rat(o,132)for o in [-1,20,-120,300,-330,132]]
    W=[c+eps*u for c,u in zip(J5,Q4+[Fr(0)])]
    K=[rat(0),rat(-1),rat(1)]
    def h(N):return integ(mul(K,mul(nodal(N,rat),W,Fr(0)),Fr(0)),rat)
    assert h(X)==0
    for i,v in enumerate(g):assert h(X[:i]+X[i+1:])==eps*v
    return a,X,g,W,eps

def mesh():
    a,X,gg,W,eps=gram()
    K=fmpq_poly([fmpq(v.numerator,v.denominator)for v in W])
    assert K.degree()==5 and K.leading_coefficient()==1
    # The perturbation is made on a true monic fifth Jacobi polynomial.
    roots=[]
    for a0,b in ((65,75),(245,255),(485,495),(725,735),(909,919)):
        l,h=fmpq(a0,1000),fmpq(b,1000); f,g=K(l),K(h)
        assert f*g<0,(l,h,f,g)
        for _ in range(435):
            m=(l+h)/2;v=K(m)
            assert v
            if v*f>0:l,f=m,v
            else:h,g=m,v
        assert h-l<fmpq(1,10**131)
        roots.append(arb(arb((l+h)/2),arb((h-l)/2)))
    a=Q(a)
    T=list(map(Q,X[:3]))+[z]+roots+[a,o]
    assert len(T)==11 and all(t>0 and t<1 for i,t in enumerate(T)if i not in (3,10))
    g=[integ(nodal(T[:i]+T[i+1:],Q),Q)for i in range(11)]
    for v in g:guard(v)
    for i,v in zip((0,1,2,9),gg):eq(g[i]-Q(v)*Q(eps))
    b=[v/ev(nodal(T[:i]+T[i+1:],Q),t,z)for i,(v,t) in enumerate(zip(g,T))]
    assert all(abs(v)>Q('1e-7')for v in b)
    assert min(abs(u-v)for u,v in combinations(T,2))>Q('.018')
    for j in range(12):eq(dot(b,[v**j for v in T],z)-o/(j+1))
    print('Monic degree-five mesh; exact homogeneous nodal moment and original early bare ratios')
    print('Five disjoint interior root brackets, all physical scalar gaps >.018; raw scalar masses >1e-7 in modulus')
    print('Original 12 scalar moments; mass signs (+,-):',sum(v>0 for v in b),sum(v<0 for v in b))
    return a,T,g,b
if __name__=='__main__':mesh()
