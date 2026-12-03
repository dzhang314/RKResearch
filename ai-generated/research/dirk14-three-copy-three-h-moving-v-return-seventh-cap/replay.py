"""Complete seventh-row cap in the stated moving six-row G+HP2 flag."""
import contextlib
import io
from pathlib import Path
import runpy

with contextlib.redirect_stdout(io.StringIO()):
    D=runpy.run_path(str(Path(__file__).resolve().parent.parent /
                         "dirk14-three-copy-three-h-moving-v-return-six" / "replay.py"))
S,R,t,r,Y,p,z,v=(D[k] for k in ("S","R","t","r","Y","p","z","v"))
red,eq,dot,J,card,coeff,moment_row,inst=(D[k] for k in
    ("red","eq","dot","J","card","coeff","moment_row","inst"))
sites,h,ell,k,m0,m1=(D[k] for k in ("sites","h","ell","k","m0","m1"))
assert all(red(a)!=0 for a in (4*t-1,4*t-2,5-2*t))
u=p*r
C1=card(sites,1)
L4p=6-dot([coeff(C1,j) for j in range(5)],[inst(ell[j],u) for j in range(5)])
d1=(1-r)*(1-z)*(1-v)
m=S.Poly(ell[4],Y).nth(1)
eq(m,-18*(r-1)*(r-z)**2/(5*(z-2*r)))
eq(L4p*d1,-m*(u-v))
assert red(m)!=0
F5=S.prod(Y-a for a in sites)
K5F=dot([coeff(F5,j) for j in range(6)],k)
eq(K5F,-(4*t-1)*(r-1/(t+1))**3)
eq(J(F5,1)+K5F/6,0)
# Fully tilted return to 1, even if the new weight is zero.
# deltaG = beta * H follows from the original blind quintic; K5F is live.
L5F=dot([coeff(F5,j) for j in range(6)],[inst(e,1) for e in ell])
beta=red(-L5F/K5F)
UG=moment_row(sites,k[:5])
UH=moment_row(sites,[inst(e,1) for e in ell[:5]])
C=red(1-UH[1]/6)
P=red(R(1,2)-UG[1]/6)
marks=[(a-v)*b for a,b in zip(sites,h[:5])]
BG=dot(UG,marks)
BH=red(dot(UH,marks)-inst(m1-v*m0,1))
Phi=red(beta*(beta*BG+BH+(1-v)*P)+(1-v)*C)
assert red(7*t-3)!=0
eq(Phi*(r-1/(t+1)), -3*r*(r-1)**2*(7*t-3)*(r-1/t))
print("Every repeated seventh clock, including a tilted H-on-1 return and zero individual weight, is excluded by the original scalar and marked equations.")
print("A fresh erased-weight receiver has G=H=0 by the undivided degree-four cardinal pivot and cannot raise preanchor rank.")

ys=sites+[u]
C1=card(ys,1)
d2=d1*(1-u)
JP=J(C1,u)
xi=6-dot([coeff(C1,j) for j in range(6)],[inst(ell[j],u) for j in range(6)])
eq(JP*d2,-r**6*p**3*(p-t-1)**3/30)
pole=(t+1)/2
eq(xi*d2,R(6,5)*r**3*(r-1)*(4*t-2)*(p-t-1)*(p-pole))
assert all(red(pole-a)!=0 for a in (0,1,t,t+1))
assert red((r**6*p**3*(p-t-1)**3).subs(p,pole))!=0
print("For any truly fresh live clock, the only distinct physical AG pole is u=v/2, and its original primitive is nonzero.")

newH=red(JP/xi)
T=moment_row(ys,[u**(j+1)/(j+1)+newH*inst(ell[j],u) for j in range(6)])
eq(T[1],6*newH)
combined=dot(T,[(a-v)*b for a,b in zip(ys,list(h[:5])+[newH])])
actual=red(combined-newH*inst(m1-v*m0,u))
eq(actual*(r-1)*(p-pole)**2,
   5*(5-2*t)*r**5*p**3*(p-1)*(p-t)*(p-t-1)**3/288)
print("At every remaining separated live clock the original A((Y-v)H) residual is nonzero, independently of the physical v-tap split.")
