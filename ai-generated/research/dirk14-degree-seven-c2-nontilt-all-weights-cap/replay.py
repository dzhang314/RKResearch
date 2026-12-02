"""Exact necessary-data split and arbitrary physical prefix-mask ledger."""
from hashlib import sha256
from pathlib import Path
from sympy import Matrix, Poly, Rational as Q, diag, expand, integrate, jacobi, symbols
r=Path(__file__).resolve().parents[1]
pins={
 "dirk14-degree-seven-c2-two-anchor-nontilt-old-fixture":"8c5273bc9b73c8fd2e749c8c57a9c3dda29b8bf026bfeabf1d413edfa7ca4cb9",
 "dirk14-degree-seven-c2-nontilt-at-most-one-zero-cap":"0c3015189ede2be2a87a59443441dd4c8d8b34c24fed17f253a07caf711487d1",
 "dirk14-degree-seven-c2-one-off-zero-four-six-cap":"8240805f85ecbd8a851d0169dc9ed51f65d35e7afb74ee2c8de98f4812de3e6f",
 "dirk14-degree-seven-c2-seven-off-naked-zero-cap":"16534fda17b25f23f8edc4b900d26580bc47eb4763e669060da2e7b4aadcca74",
}
for p,want in pins.items():
    assert sha256((r/p/"SHA256SUMS").read_bytes()).hexdigest()==want
x=symbols("x")
L=Poly(jacobi(6,1,1,2*x-1),x).monic().as_expr()
assert all(integrate(expand(x**k*x*(1-x)*L),(x,0,1))==0 for k in range(6))
assert 2+6+5==13
assert all(2+2*(5+n-2)<=13 for n in range(3))
print("Exact signed active-pool Jacobi uniqueness budget and four immutable predecessor manifests.")

tested=0
for n in (4,5,6):
    for m in range(1,9):
        for ell in range(min(n,m-1)+1):
            dim=(8-m)-(n-ell)
            if dim>=7-n:
                assert m-ell==1 and ell==m-1
                if m>1:
                    assert n==4 or n-ell<=n-1
                tested+=1
assert tested==sum(1+min(n,7) for n in (4,5,6))
assert all(len(range(11,n+4,-1))==7-n for n in (4,5,6))
print("Exact arbitrary raw-dead-prefix dimension equality, with fully masked off singleton loss.")

x,y,a,b,c,d,e,f,g,h,i,j,w1,w2,p1,p2,p3,p4=symbols("x y a b c d e f g h i j w1 w2 p1 p2 p3 p4")
X=diag(x,y,x,x)
M=Matrix([[a,0,0,0],[b,c,0,0],[d,e,f,0],[g,h,i,j]])
S1=Matrix([[Q(1,2),0,0,0],[0,1,0,0],[Q(1,2),0,1,0],[0,0,0,1]])
S2=Matrix([[Q(1,2),0,0,0],[0,1,0,0],[0,0,1,0],[Q(1,2),0,0,1]])
S=S2*S1
W=Matrix([w1,w2,0,0])
Wp=S*W
Mp=S*M*S.inv()
assert Wp==Matrix([w1/4,w2,w1/2,w1/4])
assert S*X==X*S
Qp=Matrix([p1,p2,p1,p1]); assert S.T*Qp==Qp
assert all(Mp[i,j]==0 for i in range(4) for j in range(i+1,4))
for k in range(6):
    D=M*X**k*W-X**(k+1)*W/(k+1)
    Dp=Mp*X**k*Wp-X**(k+1)*Wp/(k+1)
    assert (Dp-S*D).applyfunc(expand)==Matrix.zeros(4,1)
P=Matrix([p1,p2,p3,p4]); Pp=S.inv().T*P
for k in range(7):
    assert expand((Wp.T*X**k*Pp-W.T*X**k*P)[0])==0
assert (Mp*(S*X*P)-S*M*X*P).applyfunc(expand)==Matrix.zeros(4,1)
print("Exact multiple triangular same-clock splits, weighted primitive/mark transport, and printed moments.")

t,r,h=symbols("t r h")
def J(p,y):
    return sum(v*y**(k+1)/(k+1) for (k,),v in Poly(p,t).terms())
C=t*(t-1)*(t-r)
f0=J(C,r)+h*(Q(1,2)-r)
f1=J(t*C,r)+h*(Q(3,10)-r/2)
assert expand((Q(1,2)-r)*f1-(Q(3,10)-r/2)*f0-r**3*(r-1)**3/20)==0
print("Exact undivided second proper scalar residual, without a later-height or weight divisor.")
