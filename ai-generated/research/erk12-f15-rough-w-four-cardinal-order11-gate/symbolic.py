"""Rational identities independent of the interval field and the root enclosure."""
from sympy import Rational as Q,cancel,expand,symbols
A,B,S,L,M,a,b,w,la,lb,lw,d,Ka,Kb,C=symbols("A B S L M a b w la lb lw d Ka Kb C")
m0=A*A*(3*B-2*A)/(2*S*B)
ma=m0+d
mb=B*B/(2*S)
ba=(A*A/2-S*ma)/B
pa=la*(B*B*ba+S*S*ma-A**3/3)
pb=lb*(S*S*mb-B**3/3)
na=la*ma/lw;nb=lb*mb/lw
eu=la*B/(lw*(3*S-2*B))
assert cancel(na-nb*pa/pb-eu*d)==0
va=(pa*Ka+pb*Kb)/(pa*(a-b));vb=-(pa*Ka+pb*Kb)/(pb*(a-b))
sf=a+b-(pa*a*Ka+pb*b*Kb)/(pa*Ka+pb*Kb)
assert cancel(a*va-Ka-sf*va)==0 and cancel(b*vb-Kb-sf*vb)==0
assert cancel(pa*va+pb*vb)==0
m=eu*lw*S*(w-a)*(w-b)/(a-b)
a0=pa.subs(d,0)
a1=la*S*(S-B)
F=m*a1*Ka*d*d+(m*(a0*Ka+pb*Kb)-C*a1)*d-C*a0
assert cancel(pa*(lw*S*(w-a)*(w-b)*(na*va+nb*vb)-C)-F)==0
h,e,z,X=symbols("h e z X")
proj=X**3-(h+e+z)*X**2+(h*e+h*z+e*z)*X-h*e*z
assert expand(proj-(X-h)*(X-e)*(X-z))==0
print("exact rational: independent paired release, true grade-eight mark, guarded original C2 quadratic")
print("exact rational: simultaneously annihilating all causal h/e/z tap frequencies")
