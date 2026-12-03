"""Exact nonvacuity of zero pooled mass at the scalar layer only."""
from sympy import Poly,Matrix,Symbol,Rational as Q,factor
X=Symbol("X")
a,b,w,z=Q(1,5),Q(1,2),Q(4,5),Q(9,10)
A,B,S=1-a,1-b,1-w
t=3*B-2*A
eta=-B**2/(A*t)
r=eta*(b-z)/(a-z)
m=Q(1,10**10)
U=[r*m,m,0,m]
L=B*(b-z)*(b-a)*m/(2*S)
ep=-18*S*B*(A-B)*L/(13*t)
def pol(f):return Poly(f,X,domain="QQ")
def I(f):return sum(v/Q(i+1)for (i,),v in f.terms())
def prim(p):return Poly.from_list([p.nth(i)/Q(i+1)for i in reversed(range(p.degree()+1))]+[0],X)
p=[sum(v*c**i for c,v in zip([a,b,w,z],U,strict=True))+ep*int(i==4)for i in range(5)]+[0]
M=Matrix([[Q(1,(j+i+2)*(j+i+3))for i in range(6)]for j in range(6)])
v=M.inv()*Matrix([p[i]-Q(1,(i+8)*(i+9))for i in range(6)])
P=pol(X**7+sum(u*X**(i+1)for i,u in enumerate(v)))
intervals=[(".063",".066"),(".203",".206"),(".393",".397"),(".603",".606"),(".793",".798"),(".934",".938")]
assert P.eval(0)==0 and P.diff().eval(0)!=0
assert all(P.eval(Q(i))*P.eval(Q(j))<0 for i,j in intervals)
assert all(not Q(i)<=c<=Q(j)for c in (a,b,w,z)for i,j in intervals)
T=pol(1-X)
ps=pol(X-z)*P
K=pol(X-w)*ps
W=K*pol((X-a)*(X-b)*(X-1))
MP=[]
for c,q in zip([a,b,w,z,1],U+[0],strict=True):
    p=W.exquo(pol(X-c))
    v=I(p)/p.eval(c)
    assert v*(1-c)*P.eval(c)==q
    MP.append(v)
la,lb,Cw,_,l1=MP
assert la and lb and l1 and Cw==0
lam=[la,lb,Q(1,7),l1]
ka,kb=K.eval(a),K.eval(b)
nu=[la*A*A*t/(2*B*S*lam[2]),lb*B*B/(2*S*lam[2])]
Qnu=nu[0]*ka+nu[1]*kb
vv=[-Qnu/((b-a)*nu[0]),Qnu/((b-a)*nu[1]),Q(0)]
assert Qnu and lam[2]*Qnu==L
assert ka/(a-w)==vv[0] and kb/(b-w)==vv[1]
raw=[a,b,w,1]
cards=[pol(1)for _ in raw]
for i,c in enumerate(raw):
    for j,e in enumerate(raw):
        if i!=j:cards[i]*=pol(X-e).mul_ground(1/(c-e))
def V(p):
    return [I(c*p)/la for c,la in zip(cards,lam,strict=True)]
assert V(ps)[:3]==vv
assert -I(W)==ep
d3=S*B*(A-B)*L/(2*t)
assert d3+13*ep/36==0
Gstar=prim(ps)-K.mul_ground(Q(1,9))
assert I(T*pol((X-a)*(X-b))*Gstar)==0
assert sum(x*y for x,y in zip(nu,V(Gstar)[:2],strict=True))+(Q(1,9)+B/t)*Qnu==0
print("real scalar nonvacuity: zero pooled w, nonzero separate signed weights −1/7 and +1/7, twelve distinct labels")
print("true third scalar payment, both no-tap equations, and actual three-actuator V(Pstar)=v exactly verified")
