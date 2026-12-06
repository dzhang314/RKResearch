"""Positive quartic and both roots of every algebraic two-recipient test."""
from itertools import combinations
from flint import nmod_poly
import sympy as S
p=10000019;R=[6975565,5512784,5000010,4487236,3024455];L=[0,*R,1]
iv=lambda y:pow(int(y)%p,-1,p);q=lambda x,y:int(x)*iv(y)%p
x=nmod_poly([0,1],p)
def main():
    z=S.symbols('z');r=S.Rational
    M=S.Matrix([[z**i/(i+2)for i in range(3)],[r(1,i+3)-z/(i+2)for i in range(3)],[r(1,i+4)-z/(i+3)for i in range(3)]])
    pos=150*(z*z-r(7,5)*z+r(9,20))**2+6*(z-r(11,12))**2+r(7,12)
    assert S.expand(43200*M.det()-pos)==0
    assert S.isprime(p) and len(set(L))==7 and all((132*t**5-330*t**4+300*t**3-120*t*t+20*t-1)%p==0 for t in R)
    n=0
    for t in R:
        for c,d in combinations(L,2):
            P=(x-c)*(x-d);m=[int((x**j*P).integral()(t)) for j in range(4)]
            delta=m[0]*m[2]-m[1]*m[1]
            Q=x*x+q(m[1]*m[2]-m[0]*m[3],delta)*x+q(m[1]*m[3]-m[2]*m[2],delta)
            a=x;b=-int(Q[1])-x
            wa=(m[1]-b*m[0])*(b-c)*(b-d);wb=-(m[1]-a*m[0])*P
            assert wa.gcd(Q).degree()==wb.gcd(Q).degree()==0
            for Y in L[1:]:
                rows=[[],[],[]]
                I=lambda i,j:pow(Y,i+j+1,p)*iv(i+j+1)%p
                for i in range(3):
                    rows[0].append(a**(i+2)*iv(i+2)%Q)
                    rows[1].append((wb*(b**(i+3)*iv(i+3)-a*b**(i+2)*iv(i+2))+wa*a**(i+3)*iv(i+3))%Q)
                    rows[2].append((I(i,3)-(a+b)*I(i,2)+a*b*I(i,1))%Q)
                u,v,w=rows
                det=sum(u[i]*(v[(i+1)%3]*w[(i+2)%3]-v[(i+2)%3]*w[(i+1)%3]) for i in range(3))
                assert det.gcd(Q).degree()==0;n+=1
    assert n==630
    print('The 43200-scaled one-clean determinant is a sum of two rational squares with positive coefficients plus 7/12.')
    print('All 630 two-clean quartic-rule prefix determinants are units modulo their monic quadratic, including either root/order.')
if __name__=='__main__':main()
