"""Canonical contact incidence after the actual sixth and movable terminal rank."""
from itertools import permutations
from flint import arb_mat
from uz_contact_verify import h,m,p,u,o,z,aQ
from uz_contact import Qh
from uz_live import ar
from sympy import Symbol,Poly,cancel,factor,gcd,lcm,QQ
q=Symbol("b")
a=(24-45*q+20*q*q)/(30*(1-q)**2)
v=2*a/q
omega=v**3*(3*v*v-15*v+20)/16
K=lambda x:x*(x-1)
c=[cancel(K(a)*a**i-omega*K(q)*q**i)for i in range(4)]
D=lcm([v.as_numer_denom()[1]for v in c],q)
N=[cancel(v*D)for v in c]
G=gcd(N,q)
assert cancel(D-24300000*q**4*(q-1)**10)==0
assert cancel(G-(10*q*q-15*q+6)*(20*q*q-45*q+24)*(30*q**3-80*q*q+75*q-24))==0
# Legitimate b guards: b=0,1 excluded; second numerator factor a=0,
# third a=b; first quadratic discriminant strictly negative.
assert 15*15-4*10*6<0
assert cancel((a-q)*30*(q-1)**2+(30*q**3-80*q*q+75*q-24))==0
C=[Poly(cancel(v/G),q,domain=QQ)for v in N]
assert [v.degree()for v in C]==[7,7,8,9]
c=[[aQ(str(v.nth(i)))for i in range(10)]for v in C]
_,lp,_,ev,_,_,_=ar(aQ)
X=list(map(m,h['xx']))
S=list(map(m,h['sig']))
H=list(map(Qh,X))
dt=lambda a,b:a[0]*b[1]-a[1]*b[0]
n=0
for k,j,l in permutations(range(5,8)):
    xJ,xL=X[j],X[l]
    v=lambda i:[H[i][e+2]-(xJ+xL)*H[i][e+1]+xJ*xL*H[i][e]for e in range(2)]
    K0,J,L=v(k),v(j),v(l)
    value=S[l]*dt(J,K0)-S[k]*dt(J,L)-S[j]*dt(L,K0)
    if k!=5:
        assert 0 not in value
        print('rotated causal order',k,j,l,'contact-free nonzero',value.str(12,radius=False))
        continue
    assert 0 in value and abs(value)<aQ("1e-70")
    E=[S[l]*(H[j][i+1]-xL*H[j][i])-S[j]*(H[l][i+1]-xL*H[l][i])for i in range(3)]
    assert 0 not in E[0]
    F=[lp(c[i+1],c[i],-xL)for i in range(3)]
    A=lp([r*E[0]for r in F[1]],[r*E[1]for r in F[0]],-o)[:9]
    B=lp([r*E[0]for r in F[2]],[r*E[2]for r in F[0]],-o)[:10]
    assert 0 not in A[-1] and 0 not in B[-1]
    # Polynomial-order-compatible Sylvester, no rejection by unknown sign.
    M=[([z]*i+A+[z]*(8-i))for i in range(9)]
    M+=[([z]*i+B+[z]*(7-i))for i in range(8)]
    res=arb_mat(M).det()
    assert 0 not in res
    n+=1
    print('rank-one causal order',k,j,l,'original contact degrees 8,9; resultant',res.str(12,radius=False))
assert n==2
print("all six fixed-mesh orders excluded for the actual canonical F8 contact; variable fibre not excluded")
