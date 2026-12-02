#!/usr/bin/env python3
import sympy as s
x,a,b,c,d,e,f,u,v,w=s.symbols("x a b c d e f u v w")
F=x**6+a*x**5+b*x**4+c*x**3+d*x**2+e*x+f
M=x**3+u*x**2+v*x+w
I=lambda p:sum(co*x**(pp[0]+1)/s.Integer(pp[0]+2)for pp,co in s.Poly(p,x).terms())
def eq(a,b=0):assert s.factor(a-b)==0,(a,b)
def data(M):
    m=[];V=[];C=[]
    for j in range(3):
        mm,r=s.div(-F*x**j,M,x)
        cc,vv=s.div(M*I(mm),F,x)
        assert s.Poly(r,x).degree()<=2
        eq(M*mm,-r-F*x**j)
        m.append(s.Poly(mm,x));V.append(s.Poly(vv,x));C.append(cc)
    return m,V,C
m,V,C=data(M)
assert [p.degree()for p in m]==[3,4,5] and m[2].nth(5)==-1
vf=(-3*a*a-2*a*u+8*b+5*u*u)/8
wf=(5*a**3-5*a*a*u-16*a*b-5*a*u*u+16*b*u+16*c+5*u**3)/16
eq(V[0].nth(5),(v-vf)*s.Rational(2,15))
eq(V[1].nth(5).subs(v,vf),(w-wf)/6)
M=M.subs({v:vf,w:wf});m,V,C=data(M)
eq(V[0].nth(5));eq(V[1].nth(5))
D=a-u+4*x
eq(C[0],-D/20)
eq(C[1]-x*C[0],D**2/480)
eq(C[2]-2*x*C[1]+x*x*C[0],-D**3/6720)
A=[x*p.as_expr()/2-I(p)for p in m]
G=[x**(j+1)/2+p for j,p in enumerate(C)]
eq(A[0]*G[1]-A[1]*G[0],-x*x*(u-a)**4/1536)
eq((A[0]*G[2]-A[2]*G[0]).subs(u,a),d*x**3/20)
for aa,gg in zip(A,G):eq((aa+x**3*gg).subs({u:a,d:0}))
eq(M.subs(u,a),x**3+a*x*x+b*x+c)
eq(V[2].nth(5).subs({u:a,d:0}))
eq((x**4*M-x*F).subs({u:a,d:0}),-x*(e*x+f))
print("Three exact quotient divisions, both triangular coefficient guards and all original equal/unequal-cofactor eighth conditions passed.")

r,z=s.symbols("r z",nonzero=True)
def sca(xs,ss,j):
    P=s.Poly(s.rem(x**j,s.prod(x-y for y in xs),x),x)
    return sum(P.nth(k)*v for k,v in enumerate(ss))
p3=s.cancel((sca([0,1,r],[r,r*r/2,r**3/3+r**4/6],3)-r**4/4)/r**4)
p4=s.cancel((sca([0,1,r],[r,r*r/2,r**3/3+r**4/6],4)-r**5/5)/r**4)
L3=((z-r)/4+p3*(1-z))/(1-r)
L4=(s.Rational(3,10)*(z-r)+p4*(1-z))/(1-r)
rd=sca([0,1,r,z],[z,z*z/2,z**3/3+z**4/6,z**4/4+z**4*L3],4)-z**5/5-z**4*L4
eq(rd,-z**3*(r-z)*(z-1)*(r*z+r+z)/(6*r))
print("The original fourth scalar factor proves the noncoincident low ingress.")
