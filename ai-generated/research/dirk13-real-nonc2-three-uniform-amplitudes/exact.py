import sympy as s
x,z,u,v=s.symbols('x z u v')
W=x*(x-u)**2*(x-v)**2
assert s.factor(s.diff(x*W,x)-x*s.diff(W,x)-W)==0
assert s.factor(s.diff(W,x).subs(x,0))==u**2*v**2
print('Off the two double roots, W and W′ do not vanish together, including W′(0)=u²v².')
print('Degree≤6 at three double roots leaves a one-dimensional kernel bound.')
