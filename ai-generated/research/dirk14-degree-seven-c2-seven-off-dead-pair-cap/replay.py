"""Exact lower triangular same-clock split of raw necessary weighted flags."""
from hashlib import sha256
from pathlib import Path
from sympy import Matrix, Rational as Q, diag, ones, symbols
r=Path(__file__).resolve().parents[1]
p=r/"dirk14-degree-seven-c2-two-anchor-single-overlap-cap"/"README.md"
assert sha256(p.read_bytes()).hexdigest()=="ab97d7deae1170e833f68dfb37f226d2ce36d8b85b0e0f35c98bd9c2fb5dd8c2"
s,t,w0,w1,d,a,b,c,e,f=symbols("s t w0 w1 d a b c e f")
X=diag(s,t,s)
M=Matrix([[d,0,0],[a,b,0],[c,e,f]])
S=Matrix([[Q(1,2),0,0],[0,1,0],[Q(1,2),0,1]])
V=Matrix([1,0,-1])
w=Matrix([w0,w1,0])
Mp=S*M*S.inv()
wp=S*w
H=w0*(M*V-d*V)
Hp=S*H
assert S*X==X*S
assert S.T*ones(3,1)==ones(3,1)
assert wp==Matrix([w0/2,w1,w0/2])
assert all(Mp[i,j]==0 for i in range(3) for j in range(i+1,3))
assert Mp[0,0]==d and Hp[0]==0
assert S*V==V/2
assert (wp[0]*(Mp*V-d*V)-Hp).applyfunc(lambda z:z.expand())==Matrix([0,0,0])
for i in range(6):
    D=M*X**i*w-X**(i+1)*w/(i+1)
    Dp=Mp*X**i*wp-X**(i+1)*wp/(i+1)
    assert (Dp-S*D).applyfunc(lambda z:z.expand())==Matrix([0,0,0])
for j in range(3):
    assert (Mp*X**j*Hp-S*M*X**j*H).applyfunc(lambda z:z.expand())==Matrix([0,0,0])
q1,q2=symbols("q1 q2")
q=Matrix([q1,q2,q1])
assert S.T*q==q
assert (Hp.T*q)[0].expand()==(H.T*q)[0].expand()
print("Exact nonconsecutive causal split, actual raw head advance, and all scalar/marked weighted identities.")
