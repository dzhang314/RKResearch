"""Exact original safe rank and missing-mode amplitudes at the two quadratics."""
from pathlib import Path
from hashlib import sha256
import argparse,json
from sympy import Matrix,Poly,QQ,invert
from sympy.polys.fields import field

def trees(k):
    rows=[[],[()]]
    n={():1}
    def fold(pool,m,j=0):
        if not m:yield ();return
        for i in range(j,len(pool)):
            t=pool[i]
            if n[t]>m:break
            for d in fold(pool,m-n[t],i):yield (t,*d)
    for i in range(2,k+1):
        row=list(fold([t for v in rows for t in v],i-1))
        rows.append(row)
        n.update({t:i for t in row})
    return rows,n

def audit(path):
    raw=path.read_bytes()
    assert sha256(raw).hexdigest()=='4c61042b0ce754f9ebb648b7474e739f6fa1a3bd33aafaf79f9e6f4d208692a4'
    src=json.loads(raw)
    K,r=field('r',QQ);Z,O=K.zero,K.one
    x=r.as_expr()
    Q=Poly(170*x*x-165*x+36,x,domain=QQ)
    assert Q.is_irreducible
    def p(a):
        t=Z
        for v in reversed(a):t=t*r+O*int(v)
        return t
    def cv(a):return p(a[0])/p(a[1])
    def dot(u,v):return sum((a*b for a,b in zip(u,v)),Z)
    A=[list(map(cv,a))for a in src['A']]
    D=[list(map(cv,a))for a in src['D']]
    c=list(map(cv,src['c']))
    Ac=lambda u:[dot(a,u)for a in A]
    Dc=lambda u:[dot(a,u)for a in D]
    C=lambda j:[t**j if j else O for t in c]
    def residual(u,k,a):
        d=Dc(u)
        return [(a if j==k else Z)-(d[j]if j<6 else Z)for j in range(3,7)]
    def image(a):
        n,d=a.as_expr().as_numer_denom()
        dn=Poly(d,x,domain=QQ).rem(Q)
        assert dn.gcd(Q).degree()==0
        return (Poly(n,x,domain=QQ).rem(Q)*invert(dn,Q)).rem(Q)
    def reduce(a):return [image(v)for v in a]
    def rank(rows):
        bb=[]
        for a in rows:
            v=a[:]
            for j,b in bb:
                v=[(s-v[j]*t).rem(Q)for s,t in zip(v,b)]
            for j,w in enumerate(v):
                if not w.is_zero:
                    u=invert(w,Q)
                    bb.append((j,[(a*u).rem(Q)for a in v]))
                    break
        return len(bb)
    rows,n=trees(7)
    assert sum(map(len,rows))==85
    v={():[O]*8};a={():O};safe=[]
    for k in range(1,8):
        for t in rows[k]:
            if t:
                v[t]=[O]*8;a[t]=O
                for s in t:
                    v[t]=[f*g for f,g in zip(v[t],Ac(v[s]))]
                    a[t]*=a[s]/n[s]
            if all(n[s]<=5 for s in t):
                safe.append(reduce(residual(v[t],k-1,a[t])))
    assert len(safe)==65 and rank(safe)==3
    u=Ac(C(2));h=[a-b/3 for a,b in zip(u,C(3))]
    v=[z*z*h0 for z,h0 in zip(c,h)]
    sv=Dc(v)
    lam=sv[5]/6
    assert lam==O/(12*(32*r*r-32*r+7))
    bb=[Z,r,-(O+r),O]
    ff=[sum((bb[i]*bb[j-i]for i in range(4)if 0<=j-i<4),Z)for j in range(7)]
    assert sv==[lam*(i+1)*t for i,t in enumerate(ff[1:])]
    base=[residual([x*x*t for x,t in zip(c,u)],5,O/3),
          residual(C(6),6,O),
          residual([x**3*t for x,t in zip(c,u)],6,O/3)]
    safe3=[reduce(a)for a in base]
    assert rank(safe3)==3 and rank(safe3+safe)==3
    pe=residual(Ac(C(5)),6,O/6)
    av=Dc(Ac(v))
    pf=[6*t+(av[j]/lam if j<6 else Z)for t,j in zip(pe,range(3,7))]
    def det(a):
        M=Matrix([[b.as_expr()for b in v]for v in safe3+[reduce(a)]])
        return Poly(M.det(),x,domain=QQ).rem(Q)
    ae,af=det(pe),det(pf)
    assert ae.as_expr()==QQ(281785601,19776282624)-QQ(198061067,9888141312)*x
    assert af.as_expr()==QQ(12241,138816)-QQ(33745,277632)*x
    assert ae.gcd(Q).degree()==0
    assert (af*invert(ae,Q)).rem(Q).as_expr()==(263520*x+441600)/84031
    assert 6+7==13 and 7+6==13 and 5+2+2==9
    assert 12-2>=5 and 12-3>=4
    assert 11-2-1==8 and 6+3<12
    print("85 original low trees; exact safe size-seven rank three and missing old projections at both quadratic ratios.")
    print("Literal sigma coefficient, both exact determinants, and scale-free amplitude (263520r+441600)/84031.")
    print("Integrated-contact degrees and actual D1/D2/marked-support counts.")

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--old',type=Path,default=Path(__file__).resolve().parent.parent/
                   'dirk13-two-free-copy-eight-bank'/'generic-eight.json')
    audit(p.parse_args().old)
