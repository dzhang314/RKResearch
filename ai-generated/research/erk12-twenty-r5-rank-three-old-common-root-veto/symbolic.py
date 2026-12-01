"""Exact common-root branch: actual sigma root carries the only rough outlier."""
from sympy.polys.fields import field
from sympy.polys.rings import ring
from sympy import QQ
from math import prod

def make(pos):
    if pos==2:
        K,g,A,xi,eta=field('a,b,xi,eta',QQ);a,b=g,A
        c=xi
        scale=-a/(2*(a-eta)); da=-a*a/2; db=scale*b*(b-eta)
    else:
        K,k,x,xi,eta=field('k,x,xi,eta',QQ)
        if pos==0:
            a,b=xi,x;scale=k;da=-a*a/2;db=scale*b*(b-eta)
        else:
            a,b=x,xi;scale=-a/(2*(a-eta));da=-a*a/2;db=k
    R,Y=ring('Y',K)
    at=lambda p,x:p.evaluate(Y,x)
    normal=scale*Y*(Y-eta)
    u=(db+b*b/2)/a
    E=2*a/3+(Y-a)*(((u*a*a-b**3/3)/db)-2*a/3)/(b-a)
    F=(Y-a)*u*da/(db*(b-a))
    def interp(v1,v2):
        q=(a*v2-b*v1)/(a*b*(b-a));p=v1/a-a*q
        return p,q
    m,n=interp(da,db)
    U=Y*Y/2+normal
    V=Y**3/3+E*normal
    P4=F*normal-m*U-n*V
    if pos==2:
        dc=(m*c*c/2+n*c**3/3)/(at(F,c)-m-n*at(E,c))
        A4=None
        c4=c*c/2+dc;v4=c**3/3+at(E,c)*dc
    else:
        Q4=P4.exquo(Y*(Y-x))
        assert Q4.degree()==1
        c=-Q4.get((0,),K(0))/Q4[(1,)]
        dc=at(normal,c)
        c4=at(U,c);v4=at(V,c)
        A4=Q4[(1,)]
    off=dc-m*c-n*c*c
    assert off
    t2=(v4*a-c4*a*a)/(a*b*(b-a))
    t1=(c4-t2*b)/a
    assert t1*da+t2*db==at(F,c)*dc
    G2=((t1*a*da+t2*b*db)/dc-a*at(F,c))/((c-a)*(c-b))
    G=a*F+G2*(Y-a)*(Y-b)
    p,q=interp(a*da,b*db)
    extra=c*dc-p*c-q*c*c
    P5=p*U+q*V+extra/off*P4-G*normal
    dst=[a,b] if pos==2 else [x,c]
    Q5=P5.exquo(Y*(Y-dst[0])*(Y-dst[1]))
    assert Q5.degree()==1
    r=-Q5.get((0,),K(0))/Q5[(1,)]
    dr=at(normal,r)
    P=-xi*eta;Q=xi+eta
    zr=-P*Q/(Q*Q+3*P)
    nodes=[a,b,c,r];d=[da,db,dc,dr]
    ratio=sum(x*(x-zr)/dd/prod(x-y for j,y in enumerate(nodes)if i!=j)
              for i,(x,dd) in enumerate(zip(nodes,d,strict=True)))
    out={}
    for k in ('c','r','off','ratio','G2','A4','P4','P5','Q5','dc','dr','db'):
        out[k]=locals()[k]
    return out

def zero_leading_branches():
    # On normal slots P4≡0 implies m=-2*n*eta/3 and
    # F=m+n E+nY/(3*gamma); check both physical row identities.
    K,g,a,b,eta,n,db=field('g,a,b,eta,n,db',QQ)
    m=-2*n*eta/3
    first=m+2*n*a/3+n*a/(3*g)
    g0=-a/(2*(a-eta))
    assert first==n*(2*g*(a-eta)+a)/(3*g)
    assert g0*a*(a-eta)==-a*a/2
    u=(db+b*b/2)/a
    da=n*a*(a-2*eta/3)
    second=u*da-m*db-n*(u*a*a-b**3/3)-n*b*db/(3*g)
    assert second==n*b*(g*b*(b-eta)-db)/(3*g)
    print('zero row-four leading coefficient forces both early rows onto the normal quadratic')

def verify():
    zero_leading_branches()
    center=make(2)
    a,b,xi,eta=center['ratio'].field.gens
    assert center['G2']==eta/(3*eta-2*xi)
    assert center['r']==xi*(2*xi-eta)/(3*eta)
    assert center['ratio']==9*eta**3/(a*(b-eta)*(eta+xi)*(3*eta-2*xi)*(eta**2-eta*xi+xi**2))
    print('third rough slot outlier: nonzero direction invariant; zero root sum instead kills final actual d')
    for pos in (0,1):
        Z=make(pos)
        K=Z['ratio'].field
        k,x,xi,eta=K.gens
        A=K(Z['A4'].numer)
        assert K(Z['G2'].numer)==(-1 if pos==0 else 1)*A
        if pos==0:
            lin=2*k*(x-eta)*(eta-2*xi)+xi*(eta-3*x+xi)
            mult=eta*(2*k*(x-eta)+xi)/(18*(x-eta)*(x-xi)**2)
        else:
            lin=2*k*(3*x-eta-xi)+x*xi*(2*xi-eta)
            mult=eta*(2*k+x*xi)/(36*k*(x-eta)*(x-xi)**2)
        assert K(Z['ratio'].numer)==-9*A*A*lin
        assert (Z['c']-Z['r'])*Z['A4']==mult*lin
        print('outlier at',('first' if pos==0 else 'second'),'rough slot: exact numerator factor forces c=r')
    print('PASS: every early common-root placement closed under its original physical guards')
if __name__=='__main__':
    verify()
