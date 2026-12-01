"""Exact normalized rational contact polynomial, with no radical branch ambiguity."""
from contact_box import S,p
from sympy.polys.fields import field
from general_cofactor import kernel

def coefficients(geometry):
    fd,fu=geometry
    F,b=field("b",S.QQ)
    Z,O=F.zero,F.one
    delta=F.from_expr(fd)
    u=F.from_expr(fu)
    k,*_,cm=kernel(81*O/256,b,O/9,delta,u,Z,O,bool)
    return F,b,delta,u,cm

def audit(geometry):
    F,b,delta,u,cm=coefficients(geometry)
    Z,O=F.zero,F.one
    ev=u*(O-3*delta)+2*delta*delta
    od=O+(2*u-3*O)*delta
    x,y=cm([ev,-od]),cm([-delta,Z,O])
    g=x[0]*y[1]-x[1]*y[0]
    assert g.numer.degree()==17 and g.denom.degree()==19
    fs=g.numer.factor_list()[1]
    assert len(fs)==1 and fs[0][0].degree()==17 and fs[0][1]==1
    t=S.Poly(g.numer.as_expr(),S.Symbol("b"),domain=S.QQ)
    a1,a2=p(18467,81920),p(7387,32768)
    assert t.count_roots(a1,a2)==1 and g.numer.gcd(g.denom).degree()==0
    print("Normalized contact: one simple irreducible degree-17 numerator root, unit denominator on it.",flush=True)
    return g
