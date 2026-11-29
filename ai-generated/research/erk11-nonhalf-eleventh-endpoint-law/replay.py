from sympy import symbols, integrate, expand, factor, Rational
assert __debug__
w,y,t,z=symbols("w y t z")
W1=lambda w:w*w*(w-y)**2
W2=lambda w:w*(w-y)*(t*y-(2*t-1)*w)
J1=integrate(W1(z),(z,0,w))
J2=integrate(W2(z),(z,0,w))
a=J1.subs(w,y)
b=J2.subs(w,y)
assert expand(a-y**5/30)==0 and expand(b+y**4/12)==0
assert expand(b*J1-a*J2+y**4*(w-t*y)*W1(w)/60)==0
assert expand(y*W2(t*y)+2*W1(t*y))==0
assert expand(b*W1(t*y)-a*W2(t*y)+y**4*W1(t*y)/60)==0
print("Crossed primitives:",factor(b*J1-a*J2))
print("At the tied clean clock the row coefficient is -y^4 W1(v)/60 (before b_v).")
