"""True seventh determinant and exact equal-clock raw11 -> raw12 projections."""
from sympy import Matrix, Poly, Symbol, cancel, expand, factor, fraction
from sympy import gcd, integrate, resultant, solve, symbols

# Normalize the two earlier living labels as 1,j.
T,j,k,h,t=symbols("T j k h t")
f=T**2*(T-1)*(T-j)*(1+k*T)
P=Poly(cancel(f.diff(T)/T),T)
Jf=integrate(f,T)
F=Poly((T-1)*(T-j)*f.diff(T)+h*(T-1)*f-t*Jf,T)
JF=Poly(integrate(F.as_expr(),T),T)
cols=[]
for w in ((T-1)*f,T*(T-1)*f):
    rem=Poly(w,T).rem(P)
    cols.append(Matrix([rem.nth(i) for i in range(3)]))
normal=cols[0].cross(cols[1]).applyfunc(factor)

def projection(pol):
    rem=pol.rem(P)
    return factor(sum(normal[i]*rem.nth(i) for i in range(3)))

fx,fy=F.eval(1),F.eval(j)
gx,gy=JF.eval(1),JF.eval(j)
det=factor((j-1)*fx*fy*projection(JF)
           -(j*gx*fy-gy*fx)*projection(F)
           -(gy*fx-gx*fy)*projection(Poly(T,T)*F))
S=(j**3*(9*k**4+31*k**3+31*k**2+k)
   +j**2*(-6*k**4+6*k**3+57*k**2+64*k-1)
   +j*(-16*k**3-27*k**2+14*k+41)-10*k**2-28*k-22)
assert cancel(det-j**7*t**2*(j-1)**4*(k+1)*(j*k+1)*(h+t-2)*S/(118125000*k**4))==0
print("seventh factorization",flush=True)

# Original-clock coefficient equations, then actual retap clock normalization.
X,x,y,R=symbols("X x y R")
Q=(X-x)*(X-y)
p=x*y
f=X**2*Q*(1+R*X)
F0=X*(-1+20*X-120*X**2+300*X**3-330*X**4+132*X**5)
eq=Poly(expand(Q*f.diff(X)+h*(X-x)*f+2*p**2*F0-t*integrate(f,X)),X)
hv=3*R*y+40*y-5-5*y/x
tv=cancel(3*eq.nth(3).subs({h:hv,t:0})/p)
assert cancel(eq.nth(2).subs(h,hv))==0
assert cancel(eq.nth(3).subs({h:hv,t:tv},simultaneous=True))==0
assert cancel(eq.as_expr().diff(X).subs(X,x)
              -x**2*((x-y)**2*(1+R*x)+2*y**2*F0.diff(X).subs(X,x)))==0
norm={y:j*x,R:k/x}
hv=cancel(hv.subs(norm,simultaneous=True))
tv=cancel(tv.subs(norm,simultaneous=True))
kn=-1-2*j*j*F0.diff(X).subs(X,x)/(j-1)**2

def primitive_numerator(g):
    g=Poly(fraction(cancel(g.subs(k,kn)))[0],j,x).primitive()[1]
    for wd in (x,j,j-1):
        q=Poly(wd,j,x)
        while g.rem(q).is_zero:
            g=g.exquo(q)
    return g.as_expr()

A,B=[primitive_numerator(eq.nth(i).subs(norm,simultaneous=True).
                         subs({h:hv,t:tv},simultaneous=True)) for i in (4,5)]
assert [Poly(w,x,j).degree(x) for w in (A,B)]==[15,15]

def project(g):
    rr=Poly(resultant(A,g,x),j).primitive()[1]
    powers=[]
    for wd in (j,j-1):
        q=Poly(wd,j)
        n=0
        while rr.rem(q).is_zero:
            rr=rr.exquo(q)
            n+=1
        powers.append(n)
    return rr,tuple(powers)

base,powers=project(B)
assert (base.degree(),powers)==(60,(120,90))
print("base",base.degree(),powers,flush=True)
work=(k+1,j*k+1,hv+tv-2,S)
out=[]
for g in work:
    z,ps=project(primitive_numerator(g))
    out.append((z.degree(),ps,gcd(base,z).degree()))
assert out==[(15,(0,30),0),(15,(45,30),0),(30,(90,60),0),(75,(150,120),0)]
print("repeat raw12",out)
