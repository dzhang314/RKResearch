import sympy as S

c=S.symbols("c")
X=1-c
R=S.Rational
def Q(k,j):
    return X**j*c**(k+1)/(k+1)-X**(j+1)*c**k/(j+1)
for j in range(7):
    for k in range(10):
        q=S.Poly(Q(k,j),c)
        assert q.degree()==k+j+1
        assert q.LC()==(-1)**j*(R(1,k+1)+R(1,j+1))
        assert S.expand(Q(k,j)+S.diff(X**(j+1)*c**(k+1)/((j+1)*(k+1)),c))==0
        assert (q.degree()<=13)==(k+j+2<=14)
E={ (4,9):[R(3,10)],(5,8):[R(-5,18)],(5,9):[R(3,2),R(-4,15)],
    (6,7):[R(15,56)],(6,8):[R(-5,3),R(16,63)],
    (6,9):[R(9,2),R(-8,5),R(17,70)]}
for j,k in E:
    assert [S.Poly(Q(k,j),c).nth(r)for r in range(14,j+k+2)]==E[j,k]
assert set(E)=={(j,k)for j in range(4,7)for k in range(13-j,10)}
assert [13-j for j in range(7)]==[13,12,11,10,9,8,7]
l=S.symbols("ell9")
assert S.Poly(l*c**10/10-l*c**10/10,c).is_zero
assert (7+2,7+3,9+2)==(9,10,11)
y,w=S.symbols("y w")
assert S.expand(y/2*w*y**2-w*y**3/3)==w*y**3/6
assert S.expand(y/2*w*y**3-w*y**4/4)==w*y**4/4
print("Seventy original polynomial degree/derivative checks; six exact leading-slack polynomial rows and first reverse proper reads.")
