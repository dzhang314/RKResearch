"""Exact rank floor for the first six fixed Boole rows and any seventh."""
from functools import reduce
from operator import mul

import sympy as S
from sympy.polys.fields import field

K,t=field("t",S.QQ)
Z,O=K.zero,K.one
u=S.symbols("t")


def q(v):return K(S.Rational(v))
def p(v,j):return v**j if j else O
def prod(v):return reduce(mul,v,O)
def dot(a,b):return sum((x*y for x,y in zip(a,b)),Z)


def inter(x,v):
    return sum((w*prod((t-y)/(z-y)for j,y in enumerate(x)if j!=i)
                for i,(z,w) in enumerate(zip(x,v))),Z)


def solve(a,b):
    m=[list(x)+[y]for x,y in zip(a,b)]
    det=O
    n=len(m)
    for j in range(n):
        i=next(i for i in range(j,n)if m[i][j])
        if i!=j:
            m[i],m[j]=m[j],m[i]
            det=-det
        z=m[j][j];det*=z
        m[j]=[v/z for v in m[j]]
        for i in range(n):
            if i!=j:
                z=m[i][j]
                m[i]=[v-z*w for v,w in zip(m[i],m[j])]
    return [r[-1]for r in m],det


def build():
    c=list(map(q,("0","1/4","1/2","3/4","1","1")))
    A=[list(map(q,r))for r in (
        ("0",),("1/8","1/8"),("-1/12","2/3","-1/12"),
        ("1/8","1/4","1/4","1/8"),("0","4/7","-1/7","4/7","0"),
        ("7/90","16/45","2/15","16/45","7/90","0"))]
    assert [sum(r,Z)for r in A]==c
    assert [dot(r,c)for r in A]==[x*x/2 for x in c]
    h=[dot(a,[v*v for v in c])-x**3/3 for a,x in zip(A,c)]
    cr=c[1:5];hr=h[1:5]
    assert h[0]==h[5]==Z and all(hr) and len(set(cr))==4
    B=lambda j:[dot(a,[p(x,j)for x in c])-z**(j+1)/(j+1)
                for a,z in zip(A,c)]
    G=lambda j:[dot(a,[v*p(x,j)for x,v in zip(c,h)])for a in A]
    T3,T4,R0,R1=[inter(cr,[v/w for v,w in zip(f[1:5],hr)])
                 for f in (B(3),B(4),G(0),G(1))]
    for f,hyp,d in ((B(3),T3,1),(B(4),T4,2),(G(0),R0,1),(G(1),R1,2)):
        assert f[0]==f[5]==Z and hyp.numer.degree()<=d and hyp.denom.degree()==0
    C=inter(cr,hr)
    b,s=G(2),B(5)
    assert b[0]==b[5]==s[0]==s[5]==Z
    V=inter(cr,[v/w for v,w in zip(b[1:5],hr)])
    W=inter(cr,[v/w for v,w in zip(s[1:5],hr)])
    pivot=(t-1)*(2*t-1)*(4*t-3)*(4*t-1)
    for clean,ht in ((True,Z),(False,C)):
        cc,hh=c+[t],h+[ht]
        features=[[p(x,j)for j in range(5)]+[v,x*v]for x,v in zip(cc,hh)]
        target=[t**(j+1)/(j+1)+ht*v for j,v in enumerate((Z,Z,O,T3,T4))]+[ht*R0,ht*R1]
        r,d=solve(list(map(list,zip(*features))),target)
        assert dot(r,[p(x,2)for x in cc])-t**3/3==ht
        first=dot(r,[p(x,2)*h for x,h in zip(cc,hh)])-ht*V
        second=dot(r,[p(x,5)for x in cc])-t**6/6-ht*W
        if clean:
            assert d==-t*(t-1)*(5*t*t-5*t+1)/1835008
            assert first==t**3*(t-1)**3/(384*(5*t*t-5*t+1))
        else:
            assert d==-5*pivot/25690112
            f,g=36*t*t-92*t+55,1508*t*t-2460*t+975
            assert first==pivot*f/1792
            assert second==pivot*g/13440
            assert S.gcd(S.Poly(f.numer.as_expr(u),u),
                         S.Poly(g.numer.as_expr(u),u)).degree()==0
    print("Clean seventh: exact unary excess cannot vanish at a live D4 feature determinant.")
    print("Nonzero height: cubic required; two original unary excesses have coprime quadratic factors.")
    print("No pure-old grade-seven rank loss in the fixed-six, moving-seventh P4 decoder.")


if __name__=="__main__":
    build()
