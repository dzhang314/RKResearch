"""Exact causal two-error head on a three-dormant-contact scalar model."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'erk12-twenty-beta-protected-twin'))
from prefix import q,s,X,head,catalog,tree,tree_rows,basis,solve,pe,ae,size,mpoly
from flat import padd,pmul,sc,divp,polyroots,derive,ipoly,ellK
from functools import reduce
from math import prod

K=s.QQ.algebraic_field(s.sqrt(15))
Z,O=K.zero,K.one
TT=catalog(5)
T3=[t for t in TT if size(t)<=3];T4=[t for t in TT if size(t)<=4]
R=X**6-q(5,2)*X**5+q(25,11)*X**4-q(10,11)*X**3+q(5,33)*X**2-X/132

def oldhead(e):
    base=head(e)
    A=base[:5];L=A[-1]+[0];B=base[6][:5]
    for t in [-1,2,3]:
        A.append([(1-t)*v+t*w for v,w in zip(L,B,strict=True)]+[0]*(len(A)-5))
    return A

def P_choose():
    a=(K(15)-K(2)*K.from_sympy(s.sqrt(15)))/33
    return [Z,(O-a)/4,-O,O]

def rank(A,T,H=K):
    return len(basis([A[t]for t in T],[H.zero]*len(T),H))
def flatpoly(rows,T,ts):
    piv={};rel=[]
    for t,b in zip(T,ts,strict=True):
        r=list(rows[t])
        for j in range(len(r)):
            if not r[j]:continue
            if j not in piv:
                d=O/r[j];piv[j]=([d*a for a in r],sc(d,b));break
            d=r[j];v,a=piv[j]
            r=[x-d*y for x,y in zip(r,v,strict=True)]
            b=padd(b,sc(-d,a),K)
        else:
            if any(b):rel.append(b)
    return rel
def pp_poly(P):return s.Poly.from_list(P[::-1],gens=X,domain=K)
def fitcoeff(C,Y):
    return solve([[u**i for i in range(len(C))]for u in C],Y,K)

def witness(x0=q(3,7),verbose=True):
    P=P_choose();sv=K(1)/2;x0=K.from_sympy(x0)
    ee=pe(ipoly([Z]+P,K),sv,K)/pe(ipoly(P,K),sv,K)
    T=polyroots([Z,ee,x0],K)
    yy=pe(ipoly([Z]+T,K),sv,K)/pe(ipoly(T,K),sv,K)
    assert all(pe(P,t,K)for t in [ee,x0,yy,sv])
    assert len({K.to_sympy(v)for v in [Z,ee,x0,yy,sv]})==5
    A=[[K.from_sympy(s.sympify(k))for k in r]for r in oldhead(K.to_sympy(ee))]
    F0=tree(A,TT,K)
    assert [rank(F0,T)for T in [T3,T4,TT]]==[4,5,6]
    A.append(solve([F0[t]for t in T3],[x0**size(t)/size(t)for t in T3],K))
    F=tree(A,TT,K)
    G={}
    for t in T4:
        d=(ae(A[7],F,t,K)-ee**size(t)/size(t))/pe(P,ee,K)
        g=(ae(A[8],F,t,K)-x0**size(t)/size(t))/pe(P,x0,K)
        G[t]=fitcoeff([ee,x0],[d,g])
        if size(t)<=3:assert not any(G[t])
    assert len(basis(list(G.values()),[Z]*len(G),K))==2
    A.append(solve([F[t]for t in T4],
                [yy**size(t)/size(t)+pe(P,yy,K)*pe(G[t],yy,K)for t in T4],K))
    F=tree(A,TT,K)
    M={}
    for t in TT:
        if t in G:M[t]=G[t]
        else:M[t]=fitcoeff([ee,x0,yy],[(ae(A[i],F,t,K)-a**size(t)/size(t))/pe(P,a,K)
                                  for i,a in zip([7,8,9],[ee,x0,yy],strict=True)])
    raw=[]
    for t in TT:
        h=[4*v for v in G[t[0]]] if len(t)==1 and size(t[0])==4 else [Z,Z]
        raw.append(F0[t]+[O if i+1==size(t)else Z for i in range(5)]+h)
    assert len(basis(raw,[Z]*len(raw),K))==10
    A.append(solve(list(F.values()),[sv**size(t)/size(t)for t in TT],K))
    F=tree(A,TT,K)
    target=[padd([Z]*size(t)+[O/size(t)],pmul(P,M[t],K),K)for t in TT]
    rel=flatpoly(F,TT,target)
    J=reduce(lambda a,b:a.gcd(b),[pp_poly(v)for v in rel]).monic()
    H,zz=divp(J.rep.to_list()[::-1],polyroots([Z,ee,x0,yy],K),K)
    assert not any(zz) and len(H)==2
    zv=-H[0]/H[1]
    assert pe(P,zv,K) and len({K.to_sympy(v)for v in [Z,ee,x0,yy,sv,zv]})==6
    A.append(solve(list(F.values()),[pe(v,zv,K)for v in target],K))
    F=tree(A,TT,K)
    assert rank(F,TT)==10
    if verbose:
        print('Exact twelve-row causal entrance; e,x,y,first contact,z:',
              *[K.to_sympy(v).evalf(14)for v in [ee,x0,yy,sv,zv]],flush=True)
        print('Final linear gcd:',pp_poly(H).as_expr(),'; physical V5 donor rank 10.',flush=True)
    return A,G,M,(ee,x0,yy,sv,zv),P

def structural_head():
    # Honest nonzero e scales every normalized rooted vector homogeneously.
    A=oldhead(q(1));F=tree_rows(A,TT)
    def M(T):return s.Matrix([F[t]for t in T])
    def Nom(T,k):return s.Matrix([[int(size(t)==i+1)for i in range(k)]for t in T])
    assert M(T3).row_join(Nom(T3,3)).rank()==4
    E=M(T4);N=Nom(T4,4)
    assert E.rank()==5 and E.row_join(N).rank()==6
    null=E.T.nullspace()
    basis0=[N.T*v for v in null]
    assert s.Matrix.hstack(*basis0).rank()==1
    p=next(v/v[-1]for v in basis0 if v[-1])
    assert sum(v*X**i for i,v in enumerate(p))==s.expand(X*(X-1)*(X-q(1,2)))
    # A representative lawful first new read suffices: the two effect
    # functionals span the fixed 2-space on (old,nominal)/V3.
    H=s.QQ;xx=H.convert(q(3,7))
    row=solve([[H.convert(v)for v in F[t]]for t in T3],[xx**size(t)/size(t)for t in T3],H)
    xrow=list(map(s.sympify,row))
    def err(w,x,t):return 4*sum(a*b for a,b in zip(w,F[t]))-x**4
    A5=M(TT);ES=s.Matrix([
        [err(A[-1],q(1),t[0]),err(xrow,q(3,7),t[0])]
        if len(t)==1 and size(t[0])==4 else [0,0] for t in TT])
    assert ES.rank()==2
    forms=Nom(TT,5).row_join(ES)
    assert A5.row_join(forms).rank()==10
    rough=[1,2,3,4,5,6]
    W=s.Matrix([(v.T*A5[:,rough]).tolist()[0]for v in forms.T.nullspace()])
    assert W.rank()==3
    C=s.diag(*[sum(A[i])for i in rough])
    assert not any(W[:,3:])
    assert W.col_join(W*C).rank()==3
    # Full actual low head, not just the affine transfer formulas.
    params=list(map(q,[0,-1,2,3]))
    bary=lambda U:[1/prod(t-u for j,u in enumerate(U)if j!=i)for i,t in enumerate(U)]
    Theta=[0]*4+bary(params);chi=[0]*4+bary(params[:3])+[0]
    assert all(sum(Theta[i]*A[i][j]for i in range(j+1,8))==0 for j in range(7))
    T=catalog(12);G=tree_rows(A,T)
    read=lambda w,t:sum(v*y for v,y in zip(w,G[t],strict=True))
    assert len(T)==7813 and all(not read(Theta,t)for t in T)
    assert all(not read(chi,t)for t in T if size(t)<=8)
    t=next(t for t in T4 if size(t)==4 and err(A[-1],q(1),t))
    assert read(chi,(t,t))!=0
    triple=[prod((4*sum(a*b for a,b in zip(row,G[t])))for _ in range(3))for row in A]
    assert sum(a*b for a,b in zip(Theta,triple,strict=True))!=0
    print('Exact head: the three separate initial rough axes in V5, 7813 true early nulls through12; actual square and next triple separate.',flush=True)
