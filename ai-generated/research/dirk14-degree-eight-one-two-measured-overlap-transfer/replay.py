import sympy as S
y,x,w,v,a,b=S.symbols("y x w v a b")
d1=w*a*y+v*b*x-w*y*y/2
d2=w*a*y*y+v*b*x*x-w*y**3/3
assert S.expand(d2-y*d1-v*b*x*(x-y)-w*y**3/6)==0
assert S.expand((d2-y*d1).subs(b,0)-w*y**3/6)==0
print("Original raw first-live scalar difference and the forced single-shared tap, with no weight division.")
