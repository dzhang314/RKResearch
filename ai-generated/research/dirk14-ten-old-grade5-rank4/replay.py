"""Literal degree-five rank-four ten-old fixture, over the selected real quadratic."""
from itertools import product,combinations_with_replacement
from math import prod
from functools import cache
from sympy import Rational as Q, Matrix, Poly, QQ, symbols, factor, CRootOf, oo, cancel
X=symbols('X')
C0=list(map(Q,['0','1/4','1/2','3/4','1','1']))
A0=[list(map(Q,row)) for row in [
['0'],['1/8','1/8'],['-1/12','2/3','-1/12'],['1/8','1/4','1/4','1/8'],
['0','4/7','-1/7','4/7','0'],['7/90','16/45','2/15','16/45','7/90','0']]]
H0=list(map(Q,['0','1/384','-1/48','1/128','-1/84','0']))
def mat(A):return Matrix([r+[0]*(len(A)-len(r))for r in A])
def pow(x,j):return x**j if j else 1
def star(x,y):return [a*b for a,b in zip(x,y)]
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def inter(a,b):
    return sum(y*prod((X-q)/(x-q)for j,q in enumerate(a)if i!=j)for i,(x,y) in enumerate(zip(a,b))).expand()
def val(f,x):return f.subs(X,x) if hasattr(f,'subs') else f
def J(f):return Poly(f,X).integrate().as_expr()
T=[Q(0),Q(0),Q(1)]
for j in range(3,6):
    T.append(inter(C0[1:j],[(dot(a,[pow(x,j)for x in C0])-t**(j+1)/(j+1))/h for a,t,h in zip(A0[1:j],C0[1:j],H0[1:j])]))
R=[]
for j in range(3):
    R.append(inter(C0[1:j+3],[dot(a,star(H0,[pow(x,j)for x in C0]))/h for a,h in zip(A0[1:j+3],H0[1:j+3])]))
def Bs(c,h,g):
    return Matrix.hstack(*[Matrix([pow(k,j)for k in c])for j in range(6)],*[Matrix(star(h,[pow(k,j)for k in c]))for j in range(3)],Matrix(g))
def B7(c,h):
    return Matrix.hstack(*[Matrix([pow(k,j)for k in c])for j in range(5)],Matrix(h),Matrix(star(h,c)))
def low(t,h,g,b):
    return Matrix([t**(j+1)/(j+1)+h*val(T[j],t)+(b*g if j==4 else 0)for j in range(5)]+[h*val(R[0],t),h*val(R[1],t)+g])
def rows7(t,h,b):
    V=B7(C0+[t],H0+[h]); assert V.det()
    a=(V.T.inv()*low(t,h,1,b)).T
    return list(a),V
def polys(v):
    return (sum(v[j]*X**j for j in range(6))).expand()
def clean_kernel(c,h,g):
    Bs0=Bs(c,h,g)
    k=Bs0.nullspace()
    if len(k)!=2:return
    F=polys(k[0]);G=polys(k[1])
    q=Poly(F*J(G)-G*J(F),X)
    return q,k,F,G
def trial(t,h,b,z,h2,g2):
    A,V=rows7(t,h,b)
    U=list((V.T.inv()*low(z,h2,g2,b)))+[Q(0)]
    c=C0+[t,z];hh=H0+[h,h2];gg=[Q(0)]*6+[Q(1),g2]
    rr=clean_kernel(c,hh,gg)
    if not rr:return
    q,k,F,G=rr
    roots=[]
    for D,m in q.factor_list()[1]:
        if D.degree()<1:continue
        for it in D.intervals(eps=Q(1,10**6)):
            lo,hi=it[0]
            if any(lo<=a<=hi for a in set(c)):continue
            roots.append((D.degree(),lo,hi,D))
    return roots, (A0+[A,U],c,hh,gg),rr
@cache
def parts(n,j=1):
    return [()] if n==0 else [(k,*a)for k in range(j,n+1)for a in parts(n-k,k)]
def rk(A,o):
    A=[row[:]for row in A];k=0
    for j in range(len(A[0])):
        s=next((i for i in range(k,len(A))if A[i][j]!=o),None)
        if s is None: continue
        A[k],A[s]=A[s],A[k]
        for i in range(k+1,len(A)):
            a=A[i][j]/A[k][j]
            A[i]=[p-a*q for p,q in zip(A[i],A[k])]
        k+=1
        if k==len(A):break
    return k
def lift(P,K,x):
    W=Poly(P,X,domain=QQ)
    return sum((K.from_sympy(a)*pow(x,j)for(j,),a in W.terms()),K.zero)
def verify():
    roots,(pA,pc,ph,pg),(P,ks,F,G)=trial(Q(3,2),Q(1,7),Q(0),Q(5,3),Q(2,9),Q(1,2))
    D=Poly(888528*X*X-713326*X-38223,X)
    assert D.is_irreducible and P.rem(D).is_zero
    assert D.count_roots(Q('0.85323'),Q('0.85324'))==1
    root=CRootOf(D.as_expr(),1)
    K=QQ.algebraic_field(root)
    y=K.from_sympy(root);q=lambda a:K.from_sympy(Q(a))
    assert all(lift(f,K,y)==K.zero for f in [F*J(G)-G*J(F)])
    c=list(map(q,pc))+[y,q(2)];h=list(map(q,ph))+[K.zero]*2;g=list(map(q,pg))+[K.zero]*2
    B=[[K.one if j==0 else x**j for j in range(6)]+[hh*pow(x,j)for j in range(3)]+[gg] for x,hh,gg in zip(c,h,g)]
    assert rk(B,K.zero)==10
    def lin(rows,vals):
        P=[a[:]+[b]for a,b in zip(rows,vals)]; n=len(P[0])-1
        for j in range(n):
            k=next(k for k in range(j,len(P))if P[k][j]!=K.zero)
            P[k],P[j]=P[j],P[k]
            d=P[j][j]; P[j]=[x/d for x in P[j]]
            for k in range(len(P)):
                if k==j:continue
                z=P[k][j];P[k]=[a-z*b for a,b in zip(P[k],P[j])]
        assert all(not any(r0)for r0 in P[n:])
        return [row[-1]for row in P[:n]]
    A=[list(map(q,tr))for tr in pA]
    for j in (8,9):
        bar=list(map(list,zip(*B[:j+1])))
        try:a=lin(bar,[c[j]**(k+1)/(k+1) for k in range(6)]+[K.zero]*4)
        except AssertionError: print("failed true clean at",j); raise
        assert [dot(p,a)for p in bar]==[c[j]**(k+1)/(k+1) for k in range(6)]+[K.zero]*4
        A.append(a)
    inv_cols=[lin(B,[K.one if i==j else K.zero for i in range(10)])for j in range(10)]
    dec=[list(z)for z in zip(*inv_cols)][:6]
    copies=[0,5,8,9]
    assert [len(a)for a in A]==list(range(1,11))
    for j in copies:
        assert [sum((c[j]**n*dec[n][i]for n in range(6)),K.zero)for i in range(10)]==[K.one if i==j else K.zero for i in range(10)]
    Z7=[];Z8=[]
    for j in copies:
        bj=[dot(A[j],a0)for a0 in zip(*B[:j+1])]
        assert bj==[c[j]**(k+1)/(k+1) for k in range(6)]+[K.zero]*4
    L=[[]];G=[];act=[]; errs=[[]for _ in range(9)]; sh=[[]for _ in range(9)]
    for n in range(1,9):
      L.append([])
      for p in parts(n-1):
        for q0 in product(*[combinations_with_replacement(L[k],p.count(k))for k in sorted(set(p))]):
          ch=[j for a in q0 for j in a]
          gamma=n*prod(G[j]for j in ch)
          v=[prod((act[j][i]for j in ch),start=K.one)for i in range(10)]
          e=[v0-(K.one*n/gamma)*pow(x,n-1)for v0,x in zip(v,c)]
          if n<=7 or max(p,default=0)<=6:assert all(e[j]==K.zero for j in copies)
          co=[dot(r,v)for r in dec]
          z=[-a for a in co]+[K.zero,K.zero]
          z[n-1]+=K.one*n/gamma
          if n<=6: assert all(a==K.zero for a in z)
          if n==7: Z7.append(z)
          if n>=7 and max(p,default=0)<=6:
              assert all(sum((a*pow(c[i],j)for j,a in enumerate(z)),K.zero)==K.zero for i in copies)
              Z8.append(z)
          errs[n].append(e)
          if max(p,default=0)<=5:sh[n].append(e)
          L[n].append(len(G));G.append(gamma);act.append([dot(w,v)for w in A])
    assert len(G)==200
    e6=sum(errs[:7],[]);e7=sum(errs[:8],[])
    nw=[list(c0)for c0 in zip(*(row[6:]for row in B))]
    assert rk(e6,K.zero)==rk(e6+nw,K.zero)==4
    assert rk(e7,K.zero)==rk(sum(sh[:8],[]),K.zero)==6
    assert rk(Z7,K.zero)==3 and rk(Z8,K.zero)==4
    print("exact quadratic-selected literal third copy; four true integrated/evaluation copies and live ten-column decoder")
    print("200 actual profiles; F6 rank 4, F7 and shallow F7 rank 6, Z7 rank 3, shallow Z8 rank 4")
    return A,c,h,g,rk(e7,K.zero)

if __name__=='__main__':
    verify()
