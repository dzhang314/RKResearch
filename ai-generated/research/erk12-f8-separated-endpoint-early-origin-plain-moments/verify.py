"""Original first-five/six plain cofactors, exact scalar moment dispatch."""
from sympy import QQ, Poly, factor, resultant
from sympy.polys.fields import field

K,l,z,h=field('l z h',QQ)
o=K(1)
def later(m,i,j):
    s=[h]
    for k in range(4):
        s.append(z*s[-1]+m[k])
        assert s[-1]-z*s[-2]==m[k]
    v=[s[k]/(k+1)for k in range(1,5)]
    det=m[i]*m[j+1]-m[j]*m[i+1]
    assert det
    b0=(m[j+1]*v[i]-m[i+1]*v[j])/det
    b1=(m[i]*v[j]-m[j]*v[i])/det
    assert v[i]==b0*m[i]+b1*m[i+1]
    assert v[j]==b0*m[j]+b1*m[j+1]
    F=[v[k]-b0*m[k]-b1*m[k+1]for k in range(4)if k not in (i,j)]
    A,B=(Poly(f.numer.as_expr(),h.as_expr())for f in F)
    assert A.degree()<=1 and B.degree()<=1
    cross=A.nth(1)*B.nth(0)-A.nth(0)*B.nth(1)
    if not cross:
        assert A.nth(0)==B.nth(0)==0
    else:
        assert factor(cross-resultant(A,B,h.as_expr()))==0
    return det,F,K.from_expr(cross)
m=[o]
for k in range(1,5):
    m.append(m[-1]*(k+1)*l/((k+1)*l-1))
    assert m[k]==(k+1)*l*(m[k]-m[k-1])
p,F,cor=later(m,0,1)
assert p==-2*l*l/((2*l-1)**2*(3*l-1))
assert cor==48*l**5*z*(2*l-1)*(z-1)
for a,b in zip(F,(4,5)):
    d=b
    for k in range(2,b+1):d*=k*l-1
    # All denominators of the actual two remaining equations are paid factors.
    assert not (a*d).denom-K(1).denom
print('Regular first-two minor:',factor(p.as_expr()))
print('Regular original h-eliminant:',factor(cor.as_expr()))
for n,nums,i,j,result in (
  (1,[0,1,3,6,10],0,1, K(4)*z*(z-1)),
  (2,[0,0,1,4,10],1,2,z*(z-1)),
  (3,[0,0,0,1,5],2,3,K(0)),
):
    m=list(map(K,nums))
    assert all(m[k]==K(k+1)/(n+1)*(m[k]-m[k-1])for k in range(1,5))
    p,F,c=later(m,i,j)
    assert c==result
    if n==3:assert F==[h*z/2,h*z*z/3]
    print('Exceptional l=1/'+str(n+1),nums,'actual h-eliminant',factor(c.as_expr()))
m=list(map(K,[0,0,0,0,1]))
assert all(m[k]==K(k+1)/5*(m[k]-m[k-1])for k in range(1,5))
print('Exceptional l=1/5 makes the four independent moments on live nodes zero')
assert QQ(1,3)-QQ(1,2)==-QQ(1,6)
print('Actual degree-two scalar quadrature for a propagated equal ratio would integrate T(T-1) as 0, not -1/6')
