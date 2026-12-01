"""Real scalar and causal support ingress, without a primal row claim."""
import sympy as S
from sympy.polys.rings import ring
K=S.QQ.algebraic_field(S.sqrt(114))
R,X=ring("X",K)
Z,O=K.zero,K.one
q=lambda i,j=1:K.from_sympy(S.Rational(i,j))
I=lambda f:sum((v/(2*k+1)for (k,),v in f.items()),Z)
J=lambda f:sum((v/(k+1)for (k,),v in f.items() if not k%2),Z)
a=q(3,7)
A=X*(X-1)*(X-a)
B=(X-1)**2*(X-q(1,7))
G=143*X**2-126*X+15
J0= -B/6
J1= -X*(X-1)**2/7

def sign(v):
    u,w=([0]*(2-len(v.to_list()))+list(v.to_list()))
    if not u:return int(w>0)-int(w<0)
    if not w or (u>0)==(w>0):return 1 if u>0 else -1
    g=w*w-114*u*u
    assert g
    return (1 if w>0 else -1)*(1 if g>0 else -1)

def replay():
    reg=-(2*X-1)**2+a
    f=[X*(X-1)*(X**i-q(6,(i+2)*(i+3)))for i in range(1,4)]
    M=[[p(q(1,5)),p(q(2,5)),p]for p in f]
    d=sum(M[0][i]*(M[1][j]*M[2][k]-M[1][k]*M[2][j])
          for i,j,k in ((0,1,2),(1,2,0),(2,0,1)))
    assert d.gcd(reg)==R.one
    for j in (-1,1):
        v=(q(63)+4*j*K.unit)/143
        Q=X**2+(v-q(15,13))*X+(30-39*v)/143
        P=(X-v)*Q
        assert not G(v) and not I(A*P) and not I(B*P)
        assert not I(Q*(X*J1-v*J0))
        assert Q(v)
        bb=( ((q(14,100),q(15,100)), ((q(1,5),q(1,4)),(q(39,50),q(4,5))))
              if j<0 else
              ((q(73,100),q(75,100)), ((q(1,100),q(1,25)),(q(3,8),q(21,50)))) )
        # Both quadratic roots are real, distinct, strict proper, and
        # separate from the chosen fourth square.
        b,c=bb
        assert sign(v-b[0])==sign(b[1]-v)==1
        assert sign(Q(c[0][0]))==sign(Q(c[1][1]))==1
        assert sign(Q(c[0][1]))==sign(Q(c[1][0]))==-1
        assert all(P(t)for t in (Z,O,a,q(1,25),q(9,25),q(3,5),q(1,9)))
        H=X*(X*X-1)*(X*X-a)*R.from_dict({(2*k,):w for (k,),w in P.items()})
        assert H.degree()==11 and H.gcd(H.diff(0))==R.one
        assert all(not J(H*X**k)for k in range(3))
        D=sum((w*sum((X**(k-1-i)/(i+1)for i in range(0,k,2)),R.zero)
               for (k,),w in H.items()if k),R.zero)
        assert H.gcd(D)==R.one
        print("Branch",j,"scalar precision 13, live original weights and three exact causal scalar gates.")
    print("The separate terminal proper pair at X=1/3 is guarded and has opposite live weights.")
    print("Scalar ingress only; the terminal-pair order-eleven cap is a separate result.")

if __name__=="__main__":replay()
