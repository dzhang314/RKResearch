"""Exact nineteen-row replay in a totally real algebraic field."""
from head13 import *

L=s.QQ.algebraic_field(s.sqrt(15),s.sqrt((15+2*s.sqrt(15))/33))
lift=lambda u:L.from_sympy(K.to_sympy(u))
zero,one=L.zero,L.one

def array(choices=(-1,-2,q(1,4),q(2,3)),place=(13,15)):
    A,L4,L5,S,P0=witness()
    A=[[lift(u)for u in r]for r in A]
    e,x,y,s0,z=map(lift,S);P=list(map(lift,P0))
    contacts=[L.from_sympy(f)for f in (q(1,2),
        (1-s.sqrt((15+2*s.sqrt(15))/33))/2,(1+s.sqrt((15+2*s.sqrt(15))/33))/2)]
    assert contacts[0]==s0
    N6=mpoly(R,L)
    assert pmul(P,polyroots(contacts,L),L)==N6
    assert all(not ellK([zero]*j+N6,L)for j in range(5))
    assert R.subs(X,1)!=0
    def cardinal(N,t):
        Q,rem=divp(N,[-t,one],L)
        assert not any(rem)
        return sc(one/pe(Q,t,L),Q)
    mass=[ellK(cardinal(N6,t),L)for t in contacts]
    psi=lambda f:ellK(f,L)-sum((b*pe(f,t,L)for b,t in zip(mass,contacts,strict=True)),zero)
    C9=[zero,e,x,y,z]+[L.from_sympy(q(v))for v in choices]
    N9=polyroots(C9,L)
    w=psi([zero]+N9)/psi(N9)
    non=C9+[w];N10=polyroots(non,L)
    assert psi(N10)==zero
    assert len({L.to_sympy(v)for v in contacts+non})==13
    assert all(pe(P,a,L)for a in non[1:])
    p=[psi(cardinal(N10,t))for t in non]
    assert all(mass) and all(p)
    for j in range(11):
        assert (sum((a*t**j for a,t in zip(p,non,strict=True)),zero)
             +sum((a*t**j for a,t in zip(mass,contacts,strict=True)),zero))==one/(j+1)/(j+2)
    for j in range(8):
        assert not sum((p*pe(P,t,L)*t**j for p,t in zip(p,non,strict=True)),zero)
    for j in range(5):
        assert not sum((p*pe(P,t,L)**2*t**j for p,t in zip(p,non,strict=True)),zero)
    d={j:(t,b,False)for j,t,b in zip([0,7,8,9,11],non[:5],p[:5],strict=True)}
    d[10]=(s0,mass[0],True)
    for j,t,b in zip(place,contacts[1:],mass[1:],strict=True):d[j]=(t,b,True)
    for j,t,b in zip([i for i in range(12,19)if i not in place],non[5:],p[5:],strict=True):d[j]=(t,b,False)
    F=tree(A,TT,L)
    for j in range(12,19):
        t,_,s_c=d[j];h=zero if s_c else pe(P,t,L)
        target=[t**size(u)/size(u)+h*pe(list(map(lift,L5[u])),t,L)for u in TT]
        A.append(solve(list(F.values()),target,L)+[zero]*(j-12))
    assert len(A)==19 and all(len(r)==i for i,r in enumerate(A))
    c0=[sum(r,zero)for r in A]
    assert all(c0[j]==d[j][0]for j in d)
    print('Thirteen distinct real scalar weights, all live; strict physical contact stages:',
          [j+1 for j in sorted(d) if d[j][2]],flush=True)
    print('Live contact clocks and masses:',[(L.to_sympy(t).evalf(8),L.to_sympy(b).evalf(8))
                                              for t,b in zip(contacts,mass,strict=True)],flush=True)
    return A,d,c0,L4,L5,P

def check():
    structural_head()
    A,d,C,L4,L5,P=array()
    F=tree(A,TT,L)
    paid=sorted(d)
    prim={t:[size(t)*ae(A[i],F,t,L)for i in range(19)]for t in TT}
    for t in TT:
        for i in paid:
            x,_,co=d[i];h=zero if co else pe(P,x,L)
            p=pe(list(map(lift,L5[t])),x,L)
            assert prim[t][i]==x**size(t)+size(t)*h*p
    cache=set();nf=0
    for t in catalog(11):
        if any(size(u)>5 for u in t):continue
        nf+=1;n=size(t)
        h=sum(size(u)for u in t if size(u)<=3);ls=tuple(u for u in t if size(u)>3)
        if (h,ls) in cache:continue
        cache.add((h,ls))
        actual=sum((d[i][1]*C[i]**h*prod((prim[u][i]for u in ls),start=one)for i in paid),zero)
        assert actual==one/n/(n+1)
    assert nf==572
    # Selected literal vectors lower-check the physical flat ranks.
    T=[t for t in T4 if size(t)==4]
    out=[[w-c**4 for w,c in zip(prim[t],C,strict=True)]for t in T]
    t0=next(t for t,w in zip(T,out,strict=True)if any(w))
    r=[]
    for n in range(6,11):
        rows=[v for v in F.values()]+[[c**j for c in C]for j in range(n)]
        rows.extend([[w*c**j for w,c in zip(v,C,strict=True)]for v in out for j in range(n-4)])
        if n>=9:rows.append([v*v for v in prim[t0]])
        r.append(len(basis(rows,[zero]*len(rows),L)))
    assert r==[12,14,15,17,18],r
    size6=tree(A,catalog(6),L)
    rr=len(basis(list(size6.values()),[zero]*len(size6),L))
    assert rr==13
    r[0]=rr
    S=tree(A,catalog(7),L)
    bad=next(t for t,f in S.items() if size(t)==7 and
          sum((d[i][1]*f[i]for i in paid),zero)!=one/56)
    print('Exact literal leaf-graft:',nf,'p flats through11;',len(cache),
          'distinct primitive products; physical flat ranks',r,'; actual size7 failure:',bad,flush=True)
if __name__=='__main__':check()
