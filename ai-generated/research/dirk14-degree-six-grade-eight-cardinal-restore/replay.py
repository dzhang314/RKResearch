"""An independent rational fixture for the two exact cardinal dependences."""
from sympy import Matrix, Poly, Rational as Q, interpolate, prod, symbols

x,t=symbols("x t")
def moment(p,k=0):
    a=Poly(p,x)
    return sum(a.nth(j)/(j+k+1) for j in range(a.degree()+1)) if not a.is_zero else Q(0)

old=[-Q(1,5),Q(1,10),Q(3,10),Q(3,5),Q(1)]
head=[Q(i,8) for i in range(1,8)]
B=prod(x-a for a in old)
L4=prod(x-a for a in head[:4])
L7=prod(x-a for a in head)
lps=[prod(b-a for a in head if a!=b) for b in head]
M=Matrix([[moment(B,i+j) for i in (1,2,3)] for j in range(3)])
p=[x**k+sum(c*x**i for i,c in enumerate(M.inv()*Matrix([-moment(B,j+k) for j in range(3)]),1))
   for k in (5,6)]
assert all(moment(B*f,j)==0 for f in p for j in range(3))
heights=[Q(1),Q(3),Q(2),-Q(1)]
g=[interpolate([(y,-f.subs(x,y)/h) for y,h in zip(head,heights)],x) for f in p]
al=[Q(1),Q(2)]
D=g[0]*al[1]-g[1]*al[0]
H,U=[],[]
for y in head:
    f=p[0].subs(x,y); k=p[1].subs(x,y)
    d=D.subs(x,y)
    assert d!=0
    H.append((k*al[0]-f*al[1])/d)
    U.append((f*g[1].subs(x,y)-k*g[0].subs(x,y))/d)
assert H[:4]==heights and U[:4]==[0]*4 and all(H)
assert all(f.subs(x,y)+q.subs(x,y)*h+a*u==0
           for f,q,a in zip(p,g,al) for y,h,u in zip(head,H,U))
mom=[[moment(B*x*prod(x-z for z in head if z!=y),j) for j in range(3)] for y in head]
mtrial=[sum(c*z for c,z in zip(m,[Q(2),Q(3),Q(1)]))+Q(5) for m in mom]
Qtrial=x*x+2*x+3
Strial=L4*(x+4)
eh=[m*h/y-Qtrial.subs(x,y) for m,h,y in zip(mtrial,H,head)]
eu=[m*u/y-Strial.subs(x,y) for m,u,y in zip(mtrial,U,head)]
card=lambda values:sum(c/a for c,a in zip(values,lps))
assert all(card([q.subs(x,y)*v+a*w for y,v,w in zip(head,eh,eu)])==0 for q,a in zip(g,al))
assert card([D.subs(x,y)*v for y,v in zip(head,eh)])==0
print("Exact rational fixture: both left-null identities hold for nonzero trial H and U contact residuals.")

rows=Matrix([[m[0],m[1],1,-y/h,-y*y/h,-y**3/h] for y,h,m in zip(head,H,mom)])
rhs=Matrix([-m[2] for m in mom])
idx=list(range(6))
sol=rows[idx,:].inv()*rhs[idx,:]
assert rows*sol==rhs
t0,t1,tau,Q0,Q1,Q2=sol
T=x*x+t1*x+t0
Qh=Q0+Q1*x+Q2*x*x
m=[v[0]*t0+v[1]*t1+v[2]+tau for v in mom]
filler=interpolate([(head[i],m[i]*U[i]/(head[i]*L4.subs(x,head[i]))) for i in (4,5)],x)
Sh=L4*filler
assert all(a*u==y*Sh.subs(x,y) for a,u,y in zip(m,U,head))
print("Exact six-row H minor forces seventh H and the third U contact follows from the two paid U contacts.")

L9=L7*T
for f,q,a in zip(p,g,al):
    tilde=Poly(f,x).exquo(Poly(x,x)).as_expr()
    nt=tilde*L9.subs(x,t)-tilde.subs(x,t)*L9
    out=Poly(nt,t).exquo(Poly(t-x,t))
    z=sum(out.nth(j)*moment(B,j+1) for j in range(out.degree()+1))+tau*tilde
    assert Poly(z,x).degree()<=5
    assert Poly(z+Qh*q+a*Sh,x).is_zero
print("Both full nine-node divided-cardinal kernel continuations are exact polynomial identities, before any filler-root assumption.")
