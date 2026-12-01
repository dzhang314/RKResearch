"""Exact original resultant when there are exactly two live old clock groups."""
import sympy as S
l,n=S.symbols("l nu")
Q=S.Rational
def main():
    m=[(l**(i+1)-n)/(i+1)for i in range(5)]
    s=S.factor(3*(m[2]-m[4])/(4*(m[2]-m[3])))
    p=S.factor((4*s-3)/6)
    E=S.factor(m[4]-(1+s)*m[3]+(s+p)*m[2]-p*m[1])
    w=S.factor((m[3]-s*m[2]+p*m[1])/(1-s+p))
    u=S.factor(2*(m[3]-w)/(3*(m[2]-w)))
    F=S.factor(u*u-s*u+p)
    a,b=S.numer(E),S.numer(F)
    assert S.degree(a,n)==1 and S.degree(b,n)==4
    result=S.factor(S.resultant(a,b,n))
    assert S.expand(result+18000*l**21*(l-1)**16*(9*l*l-14*l+9))==0
    assert S.expand(9*l*l-14*l+9-((3*l-Q(7,3))**2+Q(32,9)))==0
    assert S.expand(m[2]-2*m[3]+m[4]-(l**5/5-l**4/2+l**3/3)+n/30)==0
    assert S.expand(m[1]-3*m[2]+2*m[3]-l*l*(l-1)**2/2)==0
    print("Two live groups: original resultant = -18000*l^21*(l−1)^16*(9*l^2−14*l+9).")

if __name__=="__main__":
    main()
