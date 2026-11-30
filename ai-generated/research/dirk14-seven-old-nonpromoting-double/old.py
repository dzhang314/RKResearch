"""Exact 7-old P4 bank, two actual size-six modes, and nonpromoting self restore."""
import sys
from functools import cache
from itertools import combinations_with_replacement,product
from math import prod
from pathlib import Path
from types import SimpleNamespace
from sympy import QQ,Rational as Q,sqrt
from sympy.polys.rings import ring

RESEARCH=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(RESEARCH/"dirk14-nine-old-latest-clean-restore"))
import core
from poly import ev,add,sub,sc,hull,J as primitive,act,inter,read


@cache
def parts(n,k=1):
    if not n:return [()]
    return [(j,*z) for j in range(k,n+1)for z in parts(n-j,j)]


def rank(M):
    R=[list(t)for t in M]
    if not R: return 0
    k=0
    for j in range(len(R[0])):
        u=next((i for i in range(k,len(R)) if R[i][j]),None)
        if u is None:continue
        R[k],R[u]=R[u],R[k]
        for i in range(k+1,len(R)):
            z=R[i][j]/R[k][j]
            R[i]=[a-z*b for a,b in zip(R[i],R[k])]
        k+=1
        if k==len(R):break
    return k


def actual():
    K=QQ.algebraic_field(sqrt(2));o,i=K.zero,K.one
    q=lambda x:K.from_sympy(Q(x))
    rr=K.from_sympy(sqrt(2))
    a=i/2-rr/8;b=rr/4;t=q(-1)
    c,h,A,T,R=core.head(q)
    P=inter(c[:5],[h0*(u-i)for u,h0 in zip(c,h)])
    P1=inter(c[:5],[h0*(u*u-i)for u,h0 in zip(c,h)])
    M=hull(c[:5])
    ht=(ev(M,t)/b+ev(P,t))/(t-1)
    assert ht
    Pneg=sc(P,-i)
    E=ht*(t-1)-ev(P,t)
    assert E
    d=(ht*ev(add(sub(R[1],R[0]),act(T,Pneg)),t)+ev(primitive(Pneg),t))/E
    rr0=core.solved(core.transpose(core.feat(c,h,4,0)),
                   [t**(j+1)/(j+1)+ht*ev(T[j],t)-d*t**j for j in range(5)]+
                   [ht*(ev(R[0],t)-d)],bool,lambda _:0)+[d]
    c.append(t);h.append(ht);A.append(rr0)
    values=core.feat(c,h,4,1)
    D=core.transpose([core.solved(values,[i if k==j else o
                for k in range(7)], bool,lambda _:0)[:5]for j in range(7)])
    dec=lambda w:[read(bs,w)for bs in D]
    pr,X=ring("x",K)
    PP=lambda v:pr.from_dense(list(reversed(v)))
    J=lambda p:pr.from_dict({(k+1,):v/(k+1)for (k,),v in p.items()})
    evaluation=lambda p,a:sum((b*a**k for (k,),b in p.items()),o)
    B=X*(X-1)
    sig0=X**5-PP(dec([x**5 for x in c]))
    sig1=PP(dec([x*x*hp for x,hp in zip(c,h)]))
    F0,F1=J(sig0),J(sig1)
    assert F0==B*B*(X-a)**2/6
    assert F1.degree()==5 and not F1.rem(B*B)
    assert evaluation(sig0,a)==o and evaluation(F0,a)==o
    assert evaluation(sig1,a) and evaluation(F1,a)
    selfd=evaluation(F1,a)/evaluation(sig1,a)
    two=[[evaluation(s,a),evaluation(s,q(2))]for s in (sig0,sig1)]
    assert two[0][0]==o and two[1][0]*two[0][1]
    for idx in (0,5):
        xx=c[idx]
        assert [sum(D[j][k]*xx**j for j in range(5))for k in range(7)] == [i if k==idx else o for k in range(7)]
        assert [sum(D[j][k]*xx**(j+1)/(j+1) for j in range(5))for k in range(7)] == A[idx]+[o]*(6-idx)
    urow=[sum(D[j][k]*(a**(j+1)/(j+1)-selfd*a**j)for j in range(5))for k in range(7)]+[selfd]

    c8=c+[a]
    A8=A+[urow]
    lev=[[]];gam=[];acts=[];F=[[] for _ in range(9)];Z6,Z7,Z8=[],[],[]
    for n in range(1,9):
        lev.append([])
        for par in parts(n-1):
            slices=[combinations_with_replacement(lev[d],par.count(d))
                    for d in sorted(set(par))]
            for qset in product(*slices):
                ls=[j for u in qset for j in u]
                g=n*prod(gam[i]for i in ls)
                p=X**(n-1)*q(Q(n,g))
                v=[prod((acts[k][j]for k in ls), start=i)for j in range(8)]
                dif=[w-evaluation(p,x)for w,x in zip(v,c8)]
                rest=p-PP(dec(v[:7]))
                if n<=5:
                    assert not rest
                if n<=7 or (n==8 and max(par,default=0)<=6):
                    assert not dif[0] and not dif[5]
                    assert not rest.rem(B)
                if n<=7:assert not dif[-1]
                if n==6:Z6.append(rest)
                if n<=7:Z7.append(rest)
                if n<=8 and max(par,default=0)<=6:Z8.append(rest)
                F[n].append(dif)
                lev[n].append(len(gam));gam.append(g);acts.append([read(w,v)for w in A8])
    assert len(gam)==200
    rread=lambda a,n:rank([[p.get((j,),o)for j in range(n+1)]for p in a])
    assert rread(Z6,5)==rread(Z6+[sig0,sig1],5)==2
    assert rread(Z7,6)==5 and rread(Z8,7)==6
    sp=[evaluation(sig0,t)for t in c8]
    assert any(sp) and rank(sum(F[:6],[]))==rank(sum(F[:6],[])+[sp])==2
    return SimpleNamespace(K=K,a=a,t=t,ht=ht,c=c,h=h,A=A,
        D=D,selfd=selfd,sig0=sig0,sig1=sig1,F0=F0,F1=F1,U7=Z7,U8=Z8)


if __name__=="__main__":
    e=actual()
    print("actual seven-old P4 decoder, 200 rooted profile checks, true Z6/Z7/shallow Z8 ranks 2/5/6")
    print("two literal old integrated copies and genuine first-forward diagonal at a:",
          e.K.to_sympy(e.a),e.K.to_sympy(e.selfd))
    print("scalar degree-five mode doubly null, independent second mode live, no P5 decoder on first eight")
