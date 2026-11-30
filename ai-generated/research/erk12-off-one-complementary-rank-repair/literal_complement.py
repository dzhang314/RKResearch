"""Literal first twelve rows of the exact complementary off-one entrance."""
from certify_complement import *

def reconstruct(p):
    x,y,z,e,d,k,F,H=[p[a]for a in ('x','y','z','e','d','k','F','H')]
    z0,o=I(0),I(1)
    raw=[[I(QF(v))*e for v in row.split()]for row in rows]
    A=[list(a)for a in raw]
    B6=[I(QF(w))*e for w in weights.split()]
    old=shape(raw,T6)
    assert all(contains0(dot(B6,a)-e**size(t)/size(t))for t,a in old.items())
    A.append(B6)
    pp=[]
    def addrow(c,T,r,extra=None):
        inp=shape(A,T)
        b=[c**size(t)/size(t)+(z0 if extra is None else extra[t])for t in inp]
        a,pi=solve_rect(list(inp.values()),b,r)
        assert len(a)==len(A) and all(contains0(dot(a,w)-v)for w,v in zip(inp.values(),b,strict=True))
        assert all(I.box(v).sign()for v in pi)
        pp.extend(pi)
        A.append(a)
    addrow(x,T5,8)
    addrow(y,T5,9)
    hx=lambda r:ev(H,r)/ev(F,r)
    F6=shape(A,T6);sg=[]
    for i,c in [(8,x),(9,y)]:
        sg.append([(dot(A[i],a[:i])-c**size(t)/size(t))/hx(c)
                   for t,a in F6.items()])
    assert any((sg[0][i]*sg[1][j]-sg[1][i]*sg[0][j]).sign()
               for i in range(len(T6))for j in range(i))
    af=[]
    for g,h in zip(*sg,strict=True):
        b=(h-g)/(y-x)
        af.append([g-b*x,b])
    coeff=dict(zip(F6,af,strict=True))
    B=lambda r:{t:hx(r)*ev(v,r)for t,v in coeff.items()}
    for c in (z,d):
        addrow(c,T6,10,B(c))
    assert all(len(a)==i for i,a in enumerate(A))
    c=[sum(row,z0)for row in A]
    assert all(contains0(c[i]-v)for i,v in [(0,z0),(7,e),(8,x),(9,y),(10,z),(11,d)])
    A6=shape(A,T6);A7=shape(A,catalog(7))
    comps=[(A6,10,10),(A6,11,10),(A6,12,11),(A7,11,11),(A7,12,12)]
    for M,w,r in comps:
        _,piv=solve_rect([v[:w]for v in M.values()],[z0]*len(M),r)
        assert all(I.box(z).sign()for z in piv)
        pp.extend(piv)
    eff=[0,7,8,9,10,11]
    for t,v in A7.items():
        if size(t)==7 and len(t)==1 and size(t[0])==6:
            for i in eff:
                c0=c[i]
                target=c0**6+6*hx(c0)*ev(coeff[t[0]],c0)
                assert contains0(v[i]-target)
        else:
            assert all(contains0(v[i]-c[i]**(size(t)-1))for i in eff)
    print("Original actual low prefix: 37 B6 and 85 V7 shapes; widths 10/11/12 V6 ranks 10/10/11;",flush=True)
    print("V7 ranks 11/12 on actual widths 11/12; two independent size-six primitive responses;",
          "absolute original pivot floor",min(abs(float(mid(z)))for z in pp),flush=True)
    return A
if __name__=='__main__':
    p=verify()
    A=reconstruct(p)
    check_first(p)
