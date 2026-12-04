"""The two actual comparisons after four live proper heads."""
import sys
from math import prod
import sympy as s
assert sys.argv[1] in ("fast", "direct")
u,a,b,d,xi,e,ep=s.symbols("u a b d xi e ep")
X,Y,Z=s.symbols("X Y Z")
D=lambda v:1-v*b
G=(1-u*xi)*Z-(d+u*e)*Y+u*ep*d*X
left=D(u)*Z-u*a*Y
right=(u-1)*a*X-D(u-1)*Y
P=a*(u-1)*(u*a*(1-u*xi)-(d+u*e)*D(u))+u*ep*d*D(u-1)*D(u)
if sys.argv[1]=="fast":
    assert s.expand(a*(u-1)*D(u)*G-a*(u-1)*(1-u*xi)*left-u*ep*d*D(u)*right-P*Y)==0
    assert s.degree(P,u)==3 and P.subs(u,0)==a*d
else:
    mapped=s.cancel(G.subs({Z:u*a*Y/D(u),X:D(u-1)*Y/((u-1)*a)})*D(u)*(u-1)*a/Y)
    assert s.expand(mapped-P)==0
    samples=[s.expand(mapped.subs(u,i)) for i in range(5)]
    assert samples[0]==a*d and s.expand(sum(k*v for k,v in zip((1,-4,6,-4,1),samples)))==0
# Independent interpolation primitives, using a rational physical fixture
# for the row identity only; this is not an RK tableau or clock enumeration.
x=s.Symbol("x")
nodes=list(map(s.Integer,(-2,1,3,5)))
weights=list(map(s.Integer,(2,-3,7,11)))
d0=nodes[-1]
U3=prod(x-v for v in nodes[:3])
eps,h,w0,delta=map(s.Integer,(4,-3,13,2))
L=x-7
f_ratios=[L.subs(x,v) for v in nodes[:3]]+[s.Integer(17)]
q=-L
g4=weights[-1]*(f_ratios[-1]+q.subs(x,d0))
Q=2*x*x-3*x+(h*g4+eps*w0*q.subs(x,0))/w0
J_ratios=[-Q.subs(x,v) for v in nodes[:3]]+[delta*g4/weights[-1]-Q.subs(x,d0)]
def divided(z,values):
    if sys.argv[1]=="fast":
        return s.cancel(sum(v/prod(zi-zj for j,zj in enumerate(z) if i!=j)
                            for i,(zi,v) in enumerate(zip(z,values))))
    return s.interpolate(list(zip(z,values)),x).expand().coeff(x,len(z)-1)
assert divided(nodes,[y-delta*v for y,v in zip(J_ratios,f_ratios)])==0
B=h*weights[-1]*U3.subs(x,d0)/(w0*U3.subs(x,0))
assert divided(nodes[:3]+[s.Integer(0)],[y-eps*v for y,v in zip(J_ratios[:3],f_ratios[:3])]+[0])==B*divided(nodes,f_ratios)
for i in range(4):
    w=weights[i]; wp=w+2; mu=1-wp/w
    f=w*f_ratios[i]; jf=w*J_ratios[i]
    go=f+w*q.subs(x,nodes[i]); gp=f+wp*q.subs(x,nodes[i])
    old=(delta*g4 if i==3 else 0)
    new=jf+wp*Q.subs(x,nodes[i])
    # Choose the fixture tap making the actual retained read h'g4+eps*g'.
    tap=(new-eps*gp)/g4
    assert gp==mu*f+wp/w*go
    assert mu*(jf-eps*f)==tap*g4+eps*wp/w*go-wp/w*old
# Exceptional signed-moment positions and the real-square conclusion.
E1,E2,E3,E4,m=s.symbols("E1 E2 E3 E4 m")
for pos,wanted in [(4,(E2,-E3)),(5,(-E1,E2))]:
    M=lambda k:m if k==pos else 0
    eq=[s.expand((M(k+4)-E1*M(k+3)+E2*M(k+2)-E3*M(k+1)+E4*M(k))/m)
        for k in (2,3)]
    assert tuple(eq)==wanted
v=s.symbols("v0:4", nonzero=True)
from itertools import combinations
E=lambda vv,j:sum(prod(z) for z in combinations(vv,j))
assert s.expand(E(v,1)**2-2*E(v,2)-sum(z*z for z in v))==0
iv=tuple(1/z for z in v)
assert s.cancel(E(iv,1)-E(v,3)/E(v,4))==0
assert s.cancel(E(iv,2)-E(v,2)/E(v,4))==0
print("The true fourth-to-extra reads exclude both an inserted numeric origin and a proper repeated dirty copy.")
