"""Exact rational six-full and two-graded gates, on proven raw grade-six states."""
from hashlib import sha256
from math import factorial
from pathlib import Path
import sys

ROOT=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(ROOT/'erk12-beta-virtual-five-three-family-ten'))
from gate import Q,ev,nod,pw,dot,sol,T,l1,pp,polyfit,mul
from literal10 import base0,qt,H,qqtree,V6,size,solve,tr,virt,pad
import sympy as s

def wmom(f,r=1):
    return sum(v*Q(factorial(j)*factorial(r),factorial(j+r+1))for j,v in enumerate(f))

def primitive(f):
    return [Q(0)]+[v/Q(i+1)for i,v in enumerate(f)]

def tpoly(j):
    return [Q(1,(j+1)*(j+2))]*(j+1)+[-Q(1,j+2)]

def matrix(c,r,cols,count):
    return [[col(c[i],r[i])for i in cols]for col in
      [lambda x,u:Q(1),lambda x,u:x,lambda x,u:x*x,lambda x,u:u,
       lambda x,u:x**3,lambda x,u:x*u,lambda x,u:x**4,lambda x,u:x*x*u][:count]]

def gate(c):
    assert len(c)==len(set(c))==11 and c[0]==0 and c[-1]==1
    c=list(map(Q,c))
    S=[l1(nod(c[:i]+c[i+1:]))for i in range(11)]
    assert all(S)
    p=[S[i]/pp(c[:i]+c[i+1:],x)for i,x in enumerate(c)]
    kap=(1-c[9])**2/3*S[9]/(c[9]-1)
    r=[kap*(x-1)/s for x,s in zip(c,S,strict=True)]
    assert r[-1]==0 and all(r[:-1])
    assert all(sum(p[i]*r[i]*c[i]**j for i in range(11))==0 for j in range(9))
    tapes={}
    def install(j,where,rhs):
        where=tuple(where); k=len(where)
        t=sol(matrix(c,r,where,k),rhs[:k])
        tapes[j]=dict(zip(where,t,strict=True))
        return t
    def read(j,k):
        cols=list(tapes[j])
        return dot(matrix(c,r,cols,k+1)[k],list(tapes[j].values()))
    def first(j):
        x=c[j];return [T(0,x),T(1,x)+r[j]]
    install(9,[10],first(9))
    install(8,[9,10],first(8))
    U=polyfit(c[8:10],[(read(j,2)-T(2,c[j]))/r[j]for j in (8,9)])
    P=polyfit(c[8:10],[read(j,3)/r[j]for j in (8,9)])
    def four(j):
        return first(j)+[T(2,c[j])+r[j]*ev(U,c[j]),r[j]*ev(P,c[j])]
    install(7,range(8,11),four(7))
    V=polyfit(c[7:10],[(read(j,4)-T(3,c[j]))/r[j]for j in (7,8,9)])
    W=polyfit(c[7:10],[read(j,5)/r[j]for j in (7,8,9)])
    def six(j):
        return four(j)+[T(3,c[j])+r[j]*ev(V,c[j]),r[j]*ev(W,c[j])]
    install(6,range(7,11),six(6))
    install(5,range(6,11),six(5))
    for j in (3,4):
        install(j,range(5,11),six(j))
    tapes[10]={}
    late=[read(j,k)-six(j)[k]for j,k in [(7,3),(6,4),(6,5),(5,5)]]
    assert all(all(read(j,k)==six(j)[k]for k in range(6)if (j,k)not in
                          [(7,3),(6,4),(6,5),(5,5)])for j in range(3,11))
    target=[]
    for n in (3,4,5):
        f=nod(c[:n])
        # The following physical evaluations are rechecked by rank and
        # literal through-V6 tree combinations in literal_check().
        target.append([l1(mul(tpoly(4),f))-sum(p[j]*ev(f,c[j])*read(j,6) for j in range(n,11)),
                           -sum(p[j]*ev(f,c[j])*read(j,7) for j in range(n,11))])
        assert l1(mul(tpoly(4),f))==l1([0]*4+primitive(f))
    # A seventh actual receiver for z1: normalized unit at z2,
    # undo all six full receipts at the later six.
    nu=[Q(1)]+sol(matrix(c,r,range(5,11),6),[-a[0]for a in matrix(c,r,[4],6)])
    extra=[dot(m,nu)for m in matrix(c,r,range(4,11),8)]
    assert not any(extra[:6]) and any(extra[6:])
    x=target[0];z=extra[6:]
    G=late+target[2]+target[1]+[x[0]*z[1]-x[1]*z[0]]
    # Required eight-receiver guard; no pivot is accepted from a norm.
    sol(matrix(c,r,range(3,11),8),[Q(1)]*8)
    return dict(c=c,p=p,r=r,P=P,U=U,V=V,W=W,tapes=tapes,six=six,
                nu=nu,variation=z,late=late,target=target,all=G)

def raw_ranks(A):
    F=qqtree(A,V6,H)
    N=s.Matrix([[int(j+1==size(t))for j in range(6)]for t in V6])
    M=s.Matrix([F[t]for t in V6])
    assert [M[:,:i].rank()for i in (9,11,12,13,14)]==[8,10,11,12,13]
    assert M[:,:9].row_join(N).rank()==12
    assert M[:,:11].row_join(N).rank()==13
    assert M.row_join(N).rank()==13
    for n,a,b in [(4,6,6),(5,7,9)]:
        inds=[i for i,t in enumerate(V6)if size(t)<=n]
        B=M[inds,:9];D=N[inds,:n]
        assert B.rank()==a and B.row_join(D).rank()==b
        if n==5:
            R=s.Matrix([list(v.T*M[inds,1:6])for v in D.T.nullspace()])
            C=s.diag(*map(s.sympify,[sum(row,H.zero)for row in A[1:6]]))
            assert R.rank()==4 and R.col_join(R*C).rank()==5
    b=((),(),(),())
    east=[5*sum(q*v for q,v in zip(A[j],F[b]))-qt(Q(11,20))**5
        for j in range(6,9)]
    assert east==[qt(Q(11,20)**5/208)*a for a in (qt(Q(-1,2)),-1,qt(Q(1,2)))]
    print('Fixed 9-head actual/augmented ranks 6/6, 7/9, 8/12; five rough units and true e slope.')
    return F

def literal_check(D):
    c,p,r=D['c'],D['p'],D['r']
    A,_,_,_,poly=base0()
    for x in c[3:]:
        A.append(pad(poly(qt(x)),len(A)))
    F=raw_ranks(A)
    vnom=[[H.one if size(t)==j+1 else H.zero for t in V6]for j in range(6)]
    vrow=[[F[t][i]for t in V6]for i in range(11)]
    FQ={t:list(map(lambda x:Q(str(x)),row))for t,row in F.items()}
    host=[list(map(lambda x:Q(str(x)),row))for row in A]
    for j,W in D['tapes'].items():
        for i,w in W.items():host[i+8][j+8]=p[j]*w/p[i]
    physical_p=virt(p,Q)
    physical_R=virt([p0*q for p0,q in zip(p,r,strict=True)],Q)
    physical_c=[sum(x)for x in [list(map(lambda t:Q(str(t)),row))for row in A]]
    rows=[physical_p,[u*v for u,v in zip(physical_p,physical_c,strict=True)],
           [u*v*v for u,v in zip(physical_p,physical_c,strict=True)],physical_R,
           [u*v**3 for u,v in zip(physical_p,physical_c,strict=True)],
           [u*v for u,v in zip(physical_R,physical_c,strict=True)],
           [u*v**4 for u,v in zip(physical_p,physical_c,strict=True)],
           [u*v*v for u,v in zip(physical_R,physical_c,strict=True)]]
    J=[tr(host,w)for w in rows]
    assert [J[k][j+8]/p[j]-D['six'](j)[k]for j,k in [(7,3),(6,4),(6,5),(5,5)]]==D['late']
    for j in (3,4,5):
        f=nod(c[:j])
        u=solve(vrow+vnom,[H.zero]*11+list(map(qt,pad(f,6))),H)
        x=[sum(Q(str(a))*FQ[t][i]for t,a in zip(V6,u,strict=True))for i in range(19)]
        # x is an actual V6 combination, not a nominal stand-in over
        # the old rough, affine-family or first dead coordinates.
        assert x==[0]*11+[ev(f,b)for b in c[3:]]
        assert [l1(mul(tpoly(4),f))-dot(J[6],x),-dot(J[7],x)]==D['target'][j-3]
        if j==3:
            host1=[list(row)for row in host]
            for i,b in zip(range(4,11),D['nu'],strict=True):host1[i+8][11]+=p[3]*b/p[i]
            assert [dot(tr(host1,rows[k]),x)-dot(J[k],x)for k in range(6,8)]==[
                        p[3]*x[11]*v for v in D['variation']]
    print('Actual V6 witnesses f3,f4,f5 via rational rooted combination and raw tap replays.')

def prefixes(c,r=2):
    """Tail-independent necessary moment systems in the terminal-one branch."""
    for j in (3,4,5):
        f=nod(c[:j]);nxt=nod(c[:j+1])
        M=s.Matrix([[wmom([0]*(i+v)+nxt,r)for v in range(6-j)]
                      for i in range(4 if r==2 else 5)])
        rhs=s.Matrix([wmom([0]*i+primitive(f),r)for i in range(M.rows)])
        assert M.rank()<M.row_join(rhs).rank()
        print('Exact prefix f%d residual rank %d/%d' % (j,M.rank(),M.row_join(rhs).rank()))

if __name__=='__main__':
    c=list(map(Q,['0','11/20','27/100','1/12','21/50','67/100','18/25','4343/10000','4/5','22/25','1']))
    D=gate(c);literal_check(D);prefixes(c)
    G=D['all']
    print('Ordered rational gate residuals (decimal portraits):',*[f'{float(g):+.8e}'for g in G])
    print('Exact nine-gate rational-vector SHA-256:',
          sha256(('\n'.join(map(str,G))+'\n').encode()).hexdigest())
    assert len(G)==9 and all(G)
    assert sha256(('\n'.join(map(str,G))+'\n').encode()).hexdigest()=='6dc4960f35cf7d5e4afd9ca6c86e2f47377ab2d3a22292c2907674a0860c5fda'
