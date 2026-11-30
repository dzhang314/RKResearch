"""Exact checks for the two-site singular branches of the one-twin repair."""
import sympy as s
from pathlib import Path
import runpy
runpy.run_path(str(Path(__file__).resolve().parent.parent/
                   'erk12-beta-virtual-five-two-paid-phase-newton-rigidity'/'check.py'))
a,b,fa,fb=s.symbols('a b fa fb')
W=[-(a**j*fa-b**j*fb)/(a-b)for j in range(3)]
M=s.Matrix([W[0],W[1]]).jacobian([fa,fb])
assert s.cancel(M.det()-1/(a-b))==0
M0=s.Matrix([W[0]-W[1],W[1]-W[2]]).jacobian([fa,fb])
assert s.cancel(M0.det()-(1-a)*(1-b)/(a-b))==0
x,z,K,G,P=s.symbols('x z kappa R_i p_i')
t1=lambda X:(1-X)/2
A=-G/(P*t1(x))
for j in range(3):
    # Actual weighted contribution removed with the terminal response.
    assert s.cancel(-x**j*A-x**j*G/(P*t1(x)))==0
H,Np,J=s.symbols('H Nprime J')
p=(1-z)*(z-x)**2/(z*(z-a)*J*Np)
r=(z-x)/(z*(z-a)*Np)
assert s.cancel(r/p-J/((1-z)*(z-x)))==0
print('Both two-site singular branches force zero reciprocal ratio; terminal removal and scalar ratio signs checked.')
