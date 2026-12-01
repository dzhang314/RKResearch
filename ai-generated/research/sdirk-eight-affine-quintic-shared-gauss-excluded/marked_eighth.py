import sympy as sy
u,z=sy.symbols('u z');E=1+2*u;k=1+2*u-u*u;J=2+3*u-12*u*u+4*u**3
L=lambda t:1-20*t+90*t**2-140*t**3+70*t**4
def hom(n,d):return sy.expand(d**4-20*n*d**3+90*n*n*d*d-140*n**3*d+70*n**4)
x=z+2*u;c=z+(1+z)*u;f=sy.expand(2*hom(c,E)-k*hom(x,E));ff=sy.rem(sy.rem(f,L(z),z),J,u)
r=sy.resultant(J,ff,u);rr=sy.rem(r,L(z),z);rr0=sy.resultant(L(z),rr,z);print('actual physical eighth J and Gauss clock denominator gcd',sy.gcd(E,J),'remaining norms',sy.degree(r,z),sy.degree(rr,z),rr0!=0);print('prime factored norm',sy.factorint(sy.numer(rr0)),sy.factorint(sy.denom(rr0)));assert sy.gcd(L(z),r)==1 and rr0!=0;print('gcd over rationals',sy.gcd(L(z),r))
