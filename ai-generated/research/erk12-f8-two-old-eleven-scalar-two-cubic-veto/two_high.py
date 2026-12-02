"""Check actual added cubic U read on the previously necessary r fifth moments."""
from sympy.polys.fields import field
from sympy import QQ,factor
F,h,R,t=field('h,R,t',QQ)
Z,O=F.zero,F.one
q=lambda x,y=1:F.domain.convert(x)/F.domain.convert(y)*O
m=[Z,(h+q(1,2))/(h*R),O,h*R/(h+q(1,3))]
for j in (1,2):
 m.append(((q(1,j+2)+h*(1+R))*m[j+2]-h*R*m[j+1])/(q(1,j+3)+h))
def deriv(m):
 Ds=m[3]/2-m[4]/3-R*(m[2]/2-m[3]/3)
 As=m[4]/3-m[5]/4-R*(m[3]/3-m[4]/4)
 B=[m[k+3]-(1+R)*m[k+2]+R*m[k+1]for k in range(3)]
 CD=m[3]/2-R*m[2]/2
 T=m[3]-(t+R)*m[2]+t*R*m[1]
 Md=B[1]-t*B[0];Ma=B[2]-t*B[1]
 return Ds*T+CD*Md,As*T+CD*Ma,Ds,As,CD,T,Md
A,B,*_=deriv(m)
C=-R*R*h*(t-R)/(2*(3*h+1)**2*(4*h+1))
assert A==C and B==C*(6*R*h-5*h-1)/(5*h+1)
for z0,B in [('regular',m),('0',[Z,O,Z,Z,Z,Z]),
    ('-1/3',[Z,Z,Z,O,4*R,10*R*R]),('-1/4',[Z,Z,Z,Z,O,5*R]),('-1/5',[Z,Z,Z,Z,Z,O])]:
 print(z0,*[factor(a.as_expr())for a in deriv(B)[:2]])
