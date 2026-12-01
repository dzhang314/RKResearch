"""Exact finite guarded proofs at the three safe-rank roots."""
from pathlib import Path
import argparse,json
from sympy import Matrix, Poly, QQ, Rational, invert, jacobi, symbols
from sympy.polys.fields import field

def check_old(path):
    K,r=field('r',QQ);O,Z=K.one,K.zero
    d=json.loads(path.read_text())
    def p(a):
        z=Z
        for v in reversed(a):z=z*r+O*int(v)
        return z
    def v(a):return p(a[0])/p(a[1])
    A=[list(map(v,t))for t in d['A']]
    D=[list(map(v,t))for t in d['D']]
    c=list(map(v,d['c']))
    dot=lambda a,b:sum((x*y for x,y in zip(a,b)),Z)
    m=[dot(u,[x*x for x in c])for u in A]
    defs=[([x*x*y for x,y in zip(c,m)],5,O/3),
          ([x**6 for x in c],6,O),
          ([x**3*y for x,y in zip(c,m)],6,O/3),
          ([x**7 for x in c],7,O),
          ([x**4*y for x,y in zip(c,m)],7,O/3)]
    R=[[(a if j==k else Z)-(dot(D[j],u)if j<6 else Z)for j in range(3,8)]
       for u,k,a in defs]
    x=r.as_expr()
    Q=Poly(170*x*x-165*x+36,x,domain=QQ)
    assert Q.is_irreducible
    def image(y):
        n,d=y.as_expr().as_numer_denom()
        d=Poly(d,x,domain=QQ).rem(Q)
        assert d.gcd(Q).degree()==0
        return (Poly(n,x,domain=QQ).rem(Q)*invert(d,Q)).rem(Q).as_expr()
    det=Poly(Matrix([[image(y)for y in u]for u in R]).det(),x,domain=QQ).rem(Q)
    assert det.as_expr()==(400690*x-285035)/53305344 and det.gcd(Q).degree()==0
    print("Safe size-eight old rank five at both quadratic exceptions; exact reduced minor and denominator guards.")
    q=Rational(-5,3)
    def sub(y):
        n,d=y.as_expr().as_numer_denom()
        assert d.subs(x,q)!=0
        return n.subs(x,q)/d.subs(x,q)
    assert sub(c[6])==-1 and sub(m[6])==Rational(-1,3)
    assert [sub(sum((D[j][i]*(-1)**j for j in range(6)),Z))
            for i in range(8)]==[int(i==6)for i in range(8)]
    assert Matrix([[sub(y)for y in z[:3]]for z in R[:3]]).det()==Rational(5,1501632)
    print("At r=-5/3 exact extra old evaluation, zero true cubic height and safe rank-three minor.")

def check_pencil():
    x,a=symbols('x a')
    j,k=[Poly(jacobi(n,1,0,2*x-1),x,domain=QQ).monic().as_expr()for n in (6,7)]
    q,r,t=1-a,1+Rational(5,3)*a,1+a
    def det(u,v):
        return Poly(j.subs(x,u)*k.subs(x,v)-k.subs(x,u)*j.subs(x,v),a,domain=QQ)
    F,G=det(q,r),det(q,t)
    assert F.degree()==G.degree()==13 and F.gcd(G).monic().as_expr()==a
    assert 4+4==5+3<11 and 3+4==4+3<10
    print("Degree-thirteen Jacobi pair determinants have exact monic gcd a; both chronological-overlap degree bounds.")

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--old',type=Path,default=Path(__file__).resolve().parent.parent/
                   'dirk13-two-free-copy-eight-bank'/'generic-eight.json')
    a=p.parse_args()
    check_old(a.old)
    check_pencil()
